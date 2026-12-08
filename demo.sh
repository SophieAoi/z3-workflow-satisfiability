#!/bin/zsh
# Runs the live demos from the presentation script, one at a time.
# Press Enter to run each command. On an (optional) command, type s then
# Enter to skip it.
cd "$(dirname "$0")"
# use the project's environment, so "python" and "pytest" are the right ones
export PATH="$PWD/.venv/bin:$PATH"

# step "<what's shown>" ["<what's run>"]  (run defaults to what's shown)
step() {
  echo
  printf '\033[1;32m$ %s\033[0m' "$1"
  read -r answer
  if [[ "$answer" == s ]]; then echo "(skipped)"; return; fi
  eval "${2:-$1}"
}

# the example files don't end with a newline, so add one after cat
show() { step "cat $1" "cat $1; echo"; }

next() { echo; printf "\033[2m[Enter for $1]\033[0m"; read -r; clear; }

clear
echo "Demo 1: example3 (slide 3)"
show instances/examples/example3.txt
step "python wsp_solver.py instances/examples/example3.txt"
step "python wsp_solver.py instances/examples/example1.txt"
step "python wsp_solver.py instances/examples/example2.txt"

next "demo 2"
echo "Demo 2: One-team (slide 4)"
show instances/examples/example7.txt
step "python wsp_solver.py instances/examples/example7.txt"
step "python wsp_solver.py instances/examples/example8.txt"

next "demo 3"
echo "Demo 3: Binding-of-order (slide 8)"
step "python wsp_solver.py bo2_demo.txt"
step "python wsp_solver.py bo2_demo_ok.txt"

next "demo 4"
echo "Demo 4: a large example (slide 10)"
step "python wsp_solver.py instances/examples/example16.txt"
echo; printf '\033[2m(optional, s to skip)\033[0m'
step "python wsp_solver.py instances/examples/example3.txt z3-int"

next "the tests"
echo "Tests (slide 11, optional: about 20 s, s to skip)"
step "pytest -q"

echo
echo "Done."
