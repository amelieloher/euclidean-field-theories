# Helper files

These 42 files contain facts about the special unitary groups and consequences of the [construction](https://github.com/yang-mills-group/OpenAI-YM-20261028) on which the bridge rests. They import the modules of the construction and Mathlib, so they can only be built from the folder `bridge`:

```bash
lake build YMFlowFormal
```

Their modules have bare names, such as `import Simple`. The construction is licensed under the Apache License 2.0; its license and its notice are in [`upstream`](upstream).
