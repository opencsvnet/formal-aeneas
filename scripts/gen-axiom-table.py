#!/usr/bin/env python3
"""Render the checked Lean axiom audit as a deterministic HTML fragment."""

import argparse
import html
import re
import subprocess
import sys
from pathlib import Path


LINE_RE = re.compile(r"^'([^']+)' depends on axioms: \[(.*)\]$")
LINE_NONE_RE = re.compile(r"^'([^']+)' does not depend on any axioms$")


def git(repo: Path, *args: str) -> str:
    try:
        return subprocess.run(
            ["git", "-C", str(repo), *args],
            capture_output=True,
            text=True,
            check=True,
        ).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return ""


def parse_audit(text: str) -> list[tuple[str, list[str]]]:
    declarations = []
    for line_number, raw_line in enumerate(text.splitlines(), 1):
        line = raw_line.strip()
        if not line:
            continue
        match = LINE_RE.match(line)
        if match:
            axioms = [item.strip() for item in match.group(2).split(",") if item.strip()]
            declarations.append((match.group(1), axioms))
            continue
        match = LINE_NONE_RE.match(line)
        if match:
            declarations.append((match.group(1), []))
            continue
        raise SystemExit(f"error: axiom-audit line {line_number} is malformed: {line!r}")
    if not declarations:
        raise SystemExit("error: no declarations found in the audit file")
    return declarations


def render(declarations: list[tuple[str, list[str]]], audited: str, sha: str) -> str:
    def code(value: str) -> str:
        return f"<code>{html.escape(value)}</code>"

    output = [
        "<table>",
        "  <thead><tr><th>Rust refinement declaration</th><th>Axiom dependencies</th></tr></thead>",
        "  <tbody>",
    ]
    for name, axioms in declarations:
        dependencies = ", ".join(code(item) for item in axioms) if axioms else "<em>none</em>"
        output.append(f"    <tr><td>{code(name)}</td><td>{dependencies}</td></tr>")
    output.extend(["  </tbody>", "</table>"])
    stamp = f" @ {sha}" if sha else ""
    output.append(
        f'<p class="gen-summary">{len(declarations)} audited declarations, '
        f'audited {audited} from <code>axiom-audit.txt</code>{stamp}</p>'
    )
    return "\n".join(output)


def main() -> None:
    repo = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", default=str(repo / "axiom-audit.txt"))
    parser.add_argument("--output")
    args = parser.parse_args()

    audit_path = Path(args.input)
    declarations = parse_audit(audit_path.read_text())
    audited = git(repo, "log", "-1", "--format=%cs", "--", str(audit_path))
    if not audited:
        import datetime

        audited = datetime.datetime.fromtimestamp(
            audit_path.stat().st_mtime, tz=datetime.timezone.utc
        ).strftime("%Y-%m-%d")
    fragment = render(declarations, audited, git(repo, "rev-parse", "--short", "HEAD"))
    if args.output:
        Path(args.output).write_text(fragment + "\n")
        print(f"wrote {args.output}", file=sys.stderr)
    else:
        print(fragment)


if __name__ == "__main__":
    main()
