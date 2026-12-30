# On the computational complexity of deciding holographic entropy inequalities: code

These scripts recheck the examples of the paper *On the computational complexity of deciding holographic entropy inequalities* and test its theorems on small machines. The proofs of the paper use no computation. All arithmetic is exact, in integers and fractions.

| Script | What it checks | Place in the paper |
|---|---|---|
| `example.py` | The inequality $Q_5$, $A+B+C+D+E+ABCDE+ABC\ge ADE+ACD+ABE$: Bell values, $7<9$ on a graph with two bulk vertices, why it has no real map, its six demands, and why it holds on every graph with one bulk vertex. The row of $q$ words without a tape for $q\le8$ | Sections 2 and 3.1; $Q_5$ is (1.1), Table 1, Figures 1 and 5, the demands (2.16), the row (3.1) |
| `gray_code.py` | The Gray-code machine with $n\le4$ cells: $4n+5$ parties, three terms on the right-hand side, the value $-1$ on the graph of the run, and as many critical configurations as bulk vertices, $5,13,27,55$. For $n\le2$ the functions that belong to each critical configuration, on all pairs of core words outside its region | Section 3.3; the words of the run in Section 3.2, Lemmas 3.13, 3.15 and 3.16, Theorem 3.17, (3.10) |
| `threshold.py` | The sides of the inequality $Q_n$ of this machine for $n\le10$, for example $4752383<4752384$ with $3583$ bulk vertices for $n=10$. The element of the start demand has the entropy $1$ there, so $Q_n$ stays false if its coefficient is raised by less than $1$. For $n\le2$, $Q_n$ is valid if the coefficient is raised by $1$ | Proposition 3.11 for the machines of Section 3.3; Section 1 for $n=10$ |
| `random_machines.py` | Random machines with and without gates: if the end word is not reached, the functions of the proof are admissible on all core words and meet all demands; if it is reached, the inequality has the value $-1$ on a graph. Also the terms on the right-hand side, the Bell values, and critical configurations | Theorems 3.9 and 4.4, Lemmas 3.13 and 3.15, Proposition 2.18, (B.6), (C.1) |
| `rules.py` | The values of the three functions at a gate; the machine of a rule system on two cells, with and without each of the two rules that it depends on; random rule systems | Sections 4.1 and 4.2; Figures 8 and 9, Theorem 4.4, Lemma 4.6 |
| `triples.py` | $Q_5$ from the false inequality $S(i)\ge3S(i)$ on two elements at opposite corners, both replaced by triples. For the Gray-code machine with $n\le3$ and for the rule system on two cells, both shapes of crossing triples of splits: the labels, $8n+9$ and $4n+7$ parties, three terms on the right-hand side, the Bell values, and the value $-1$ on a graph | Section 5; Lemmas 5.1 and 5.2, proof of Theorem 1.2(b) |
| `crossing_counts.py` | Six of the $1877$ known six-party inequalities have no three pairwise crossing terms on the right-hand side; prints them | Section 1, the count of six-party inequalities |

Two modules are shared. `inequalities.py` has entropy inequalities, Bell values, the inequality of a list of demands, and the entropies of graphs by maximum flow. `machines.py` has machines, their core words, reached configurations and demands, a graph on which the inequality fails, and the three functions of the proofs.

`threshold.py` imports neither of them, nor any other script. It builds the inequality again from the definitions in the paper and computes the entropies in a different way, by a recursion along the path of bulk vertices and, for $n\le2$, from a list of all cuts. This is its use: $Q_n$ is violated by a single unit, and an error in the shared modules does not carry over to this script.

## Running

Python 3.12, standard library only. From this folder:

```
python example.py
python gray_code.py
python threshold.py
python random_machines.py
python rules.py
python triples.py
python crossing_counts.py HEIvectors.txt
```

Each script prints what it checked and ends with a line `PASS: ...`; a failed check stops it with an assertion error. On one core `random_machines.py` takes about 45 seconds, `rules.py` about 15 seconds, and each of the others less than 5 seconds.

`crossing_counts.py` reads the list of six-party inequalities that accompanies [arXiv:2309.06296](https://arxiv.org/abs/2309.06296). The list is not redistributed here. Download the ancillary file `HEIvectors.txt` from the arXiv page of that work (version 2) and give its path as the argument.

## Limits

The scripts cover the cases listed in the table, and the general statements rest on the proofs in the paper. In particular:

- That no smaller graph violates $Q_n$ is proved in the paper for every $n$. The scripts check the functions on which this proof rests for $n\le2$ and for random machines without gates.
- That $Q_n$ becomes valid when the coefficient is raised by $1$ is proved in the paper for every $n$, and checked here on all core words for $n\le2$.
- For machines with gates the paper proves that the inequality fails on some graph. The scripts construct one, a tree with unit weights, in every case they test.
- For the rule systems the functions are checked on the configurations and on the words of the demands, since the set of all core words is too large.
- That the problem is EXPTIME-complete, and that a triple does not make a smaller violating graph possible, is proved in the paper and not tested here.

The paper and this code were produced by large language models.

## License

MIT, see `LICENSE`.
