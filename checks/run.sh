#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for script in check_*.py; do
  python3 "$script"
done
for script in decide_query_interleaving.py central_packet_game.py width_coefficient.py; do
  python3 "$script" --self-check
done
