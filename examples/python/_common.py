import os
import realfp


def project():
    """The Lean project to use: $REALFP_PROJECT, else the one containing the current directory."""
    p = realfp.Project(os.environ["REALFP_PROJECT"]) if os.environ.get("REALFP_PROJECT") else realfp.Project.find()
    realfp.set_default_project(p)
    return p


def show(title, r):
    print(f"--- {title}\n{r}")
    if r.statement:
        print("    claimed:", r.statement)
