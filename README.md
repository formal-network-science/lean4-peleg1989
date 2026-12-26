# Peleg, Schäffer 1989, in Lean

A Lean 4 formalization, in progress, of Peleg, Schäffer (1989), "Graph spanners", <https://doi.org/10.1002/jgt.3190130114>.

This paper belongs to the hub [lean4-netsci-reduction](https://github.com/formal-network-science/lean4-netsci-reduction) (Network reduction), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

This page is rewritten when the formalization is done.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
