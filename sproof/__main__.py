"""Allow running SProof as `python3 -m sproof`."""

from sproof.cli import main

if __name__ == "__main__":
    raise SystemExit(main())
