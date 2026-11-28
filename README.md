# Conjectures de Luc Gillibert — recherche

Georges Gillibert (@Georgesfrance), avec l'assistance de Codex.

Fair Traversal reste ouverte dans sa generalite.
Geodesic Deletion : preuve complete de @amcolex verifiee independamment
localement ; [audit, theorem exact, axiomes et source originale](geodesic-deletion/external-amcolex-full-audit/README.md).
Ce depot contient nos resultats partiels historiques et notre audit de la
preuve externe ; nous ne revendiquons pas la resolution de @amcolex.

## Geodesic Deletion : classe cubique avec stabilisateur non trivial

Tous les graphes simples finis connexes cubiques sommet-transitifs ayant
un stabilisateur de sommet non trivial satisfont la propriete, sans
restriction de maille. Les sommets du chemin geodesique sont tous supprimes,
extremites comprises ; le graphe induit survivant est connexe et non vide.

Theoreme Lean :
`GillibertGeodesicDeletion.hasGeodesicDeletion_of_cubic_nontrivial_vertex_stabilizer`.

[Sources, hypotheses exactes, environnement et journaux](geodesic-deletion/cubic-nontrivial-stabilizer/README.md).
Deux verifications locales ont reussi avec seulement `propext`,
`Classical.choice`, `Quot.sound`. Aucune acceptation du verificateur OMA
n'est revendiquee pour cette archive de recherche.

Conjecture et enonce de reference : [catalogue LeftToSolve](https://lefttosolve.com/p/gillibert-geodesic-deletion),
credit @Gillibert ; [texte source](https://github.com/Gillibert/ConjecturesGillibert/blob/main/geodesic_deletion_conjecture.tex).
Mathlib est une dependance externe, soumise a sa propre licence.

## Autres résultats partiels publiés

- [Geodesic Deletion : restrictions vérifiées sur les contre-exemples cubiques](geodesic-deletion/cubic-counterexample-cayley/README.md).
- [Fair Traversal : 17 théorèmes conditionnels et auxiliaires Lean](fair-traversal/partial-lean-results/THEOREMS.md), avec hypothèses, axiomes, sources et journaux. Aucune résolution complète n'est revendiquée.

- [Geodesic Deletion : réduction conditionnelle à deux cas ouverts et lemmes sur les hexagones](geodesic-deletion/two-core-reduction-and-hexagon-lemmas/README.md).

- [Geodesic Deletion : classe cubique à trois involutions, deux paires minimales et maille 6](geodesic-deletion/three-involution-two-pair-girth-six/README.md), vérifiée indépendamment en Lean.

- [Geodesic Deletion : tous les graphes cubiques sommet-transitifs à deux paires minimales et maille 6](geodesic-deletion/all-two-pair-girth-six/README.md), vérifiés indépendamment en Lean.

- [Fair Traversal : gain local pondéré à deux valeurs et chemins lourds](fair-traversal/two-value-local-gain/README.md), lemmes auxiliaires revérifiés en Lean.

- [Geodesic Deletion robuste : supergraphes des cubes de cycles](geodesic-deletion/supergraphs-of-cycle-cubes/README.md), complément hamiltonien puis suppression d’une arête, vérifié indépendamment en Lean.

- [Fair Traversal : gain local intrinsèque général pour toute pondération transitive](fair-traversal/invariant-local-gain/README.md), vérifié indépendamment en Lean ; conjecture globale toujours ouverte.

- [Geodesic Deletion : tous les graphes de Haar abéliens cubiques connexes, sans restriction de maille](geodesic-deletion/abelian-haar-cubic-all-girths/README.md), vérifié indépendamment en Lean.

- [Geodesic Deletion : famille cubique à relation m f² m=f⁻², sans restriction de maille](geodesic-deletion/oriented-double-run-inversion/README.md), vérifiée indépendamment en Lean.

- [Geodesic Deletion : branches commuting et inverting réunies, sans restriction de maille](geodesic-deletion/oriented-double-run-normalized-square/README.md), vérifié indépendamment en Lean.

- [Fair Traversal : critère pondéré global vers famille équitable exacte](fair-traversal/global-weighted-criterion/README.md), vérifié indépendamment en Lean.

- [Fair Traversal : caractérisation exacte des troncatures en cliques arc-transitives, degré au moins3](fair-traversal/arc-transitive-clique-truncations/README.md), vérifié indépendamment en Lean.

- [Geodesic Deletion: actual hexagons with exactly two matching steps](geodesic-deletion/actual-two-matching-hexagon/README.md), vérifié indépendamment en Lean.

- [Fair Traversal: equivalence ponderee globale exacte et obstruction par poids](fair-traversal/global-weighted-equivalence/README.md), vérifié indépendamment en Lean.

- [Fair Traversal: caracterisation exacte des troncatures a ports paralleles](fair-traversal/parallel-clique-truncations/README.md), vérifié indépendamment en Lean.

- [Fair Traversal: critere exact entier et certificats de separation](fair-traversal/natural-weighted-equivalence/README.md), vérifié indépendamment en Lean.

- [Fair Traversal: certificat fini S4,144 chemins et46 couvertures par arete](fair-traversal/s4-uniform-fair-certificate/README.md), vérifié indépendamment en Lean.

- [Auxiliary weighted GD extension: checked C22 counterexample; catalogue GD unchanged](geodesic-deletion/weighted-extension-obstruction-c22/README.md), vérifié indépendamment en Lean.

- [Fair Traversal: spanning edge-partition closure and traceable edge-transitive pieces](fair-traversal/edge-partition-closure/README.md), vérifié indépendamment en Lean.

- [Fair: fermeture par fibres cycliques au-dessus de bases regulieres Fair (p>=3)](fair-traversal/cyclic-voltage-bundles/README.md), vérifié indépendamment en Lean.

- [Fair: graphes GP(2m,k), k^2=+/-1 modulo 2m](fair-traversal/even-generalized-petersen/README.md), vérifié indépendamment en Lean.

- [Fair: tous les GP(n,k) avec n impair et k^2=1 modulo n](fair-traversal/odd-involutory-generalized-petersen/README.md), vérifié indépendamment en Lean.

- [Fair pour deux cycles diédraux et leur couplage identité](fair-traversal/dihedral-two-cycle/README.md), vérifié indépendamment en Lean.

- [Fair pour les graphes cycliques a deux choix et differences inversibles](fair-traversal/cyclic-two-choice/README.md), vérifié indépendamment en Lean.

- [Fair pour la famille de Petersen generalisee k=4T-1, n=(k^2+1)/2](fair-traversal/balanced-gaussian-three/README.md), vérifié indépendamment en Lean.

- [Fair pour GP((K^2+1)/2,K), tout K impair au moins 3](fair-traversal/balanced-gaussian-odd/README.md), vérifié indépendamment en Lean.
- [Graphes de Petersen généralisés, multiples impairs de 17, 25 et 29](fair-traversal/odd-gp-norm-lifts/README.md) — preuves Lean et relevés des axiomes.
