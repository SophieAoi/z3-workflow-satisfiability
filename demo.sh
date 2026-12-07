#!/bin/zsh
# Runs the live demos from the presentation script, one at a time.
# Press Enter to run the next command.
cd "$(dirname "$0")"
# use the project's environment, so "python" below is the right one
export PATH="$PWD/.venv/bin:$PATH"
PY=python

step() {
  echo
  printf '\033[1;32m$ %s\033[0m' "$*"
  read -r
  eval "$@"
}

clear
echo "Demo 1: example3 (slide 3)"
step "cat instances/examples/example3.txt"
step "$PY wsp_solver.py instances/examples/example3.txt"
step "$PY wsp_solver.py instances/examples/example1.txt"
step "$PY wsp_solver.py instances/examples/example2.txt"

echo; printf 'Enter for demo 2'; read -r; clear
echo "Demo 2: binding of order (slide 7)"
step "$PY wsp_solver.py bo2_demo.txt"
step "$PY wsp_solver.py bo2_demo_ok.txt"

echo; printf 'Enter for demo 3'; read -r; clear
echo "Demo 3: a large example and the integer model (slide 9)"
step "$PY wsp_solver.py instances/examples/example16.txt"
step "$PY wsp_solver.py instances/examples/example3.txt z3-int"

echo
echo "Done."
