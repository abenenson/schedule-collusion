module

public import ScheduleCollusion.Tree.Drawing
public import ScheduleCollusion.Tree.Seeds

/-!
# Rooted views of the certificate graphs

Each drawing is checked against the actual parent array. A join table
must be rooted at vertex zero. Ordinary tables can be rerooted at a centroid.
-/

public section

namespace ScheduleCollusion.Tree

open Twig Drawing Finset

theorem join0_view : Fits join0.graph univ 0 (rose [L, L, L]) := by
  exact Drawing.full join0.graph
    (link (link (link (leaf 0) (leaf 1)) (leaf 2)) (leaf 3))
    (by decide +kernel)

theorem join1_view : Fits join1.graph univ 0 (rose [F]) := by
  exact Drawing.full join1.graph
    (link (leaf 0) (link (link (leaf 1) (link (link
      (leaf 3) (leaf 4)) (leaf 5))) (leaf 2)))
    (by decide +kernel)

theorem join2_view : Fits join2.graph univ 0 (rose [C, C]) := by
  exact Drawing.full join2.graph
    (link (link (leaf 0) (link (link (leaf 1) (leaf 2)) (leaf 3))) (link (link
      (leaf 4) (leaf 5)) (leaf 6)))
    (by decide +kernel)

theorem join3_view : Fits join3.graph univ 0 (rose [L, L, C]) := by
  exact Drawing.full join3.graph
    (link (link (link (leaf 0) (link (link (leaf 3)
      (leaf 4)) (leaf 5))) (leaf 1)) (leaf 2))
    (by decide +kernel)

theorem tree6_0_view : Fits tree6_0.graph univ 0 (rose [L, L, L, L, L]) := by
  exact Drawing.full tree6_0.graph
    (link (link (link (link (link (leaf 0) (leaf 1))
      (leaf 2)) (leaf 3)) (leaf 4)) (leaf 5))
    (by decide +kernel)

theorem tree7_4_view : Fits tree7_4.graph univ 0 (rose [L, L, E, E]) := by
  exact Drawing.full tree7_4.graph
    (link (link (link (link (leaf 0) (link (leaf 3) (leaf 4))) (link
      (leaf 5) (leaf 6))) (leaf 1)) (leaf 2))
    (by decide +kernel)

theorem tree7_7_view : Fits tree7_7.graph univ 3 (rose [C, D]) := by
  exact Drawing.full tree7_7.graph
    (link (link (leaf 3) (link (leaf 4) (link (leaf 5) (leaf 6)))) (link (link
      (leaf 0) (leaf 1)) (leaf 2)))
    (by decide +kernel)

theorem tree7_8_view : Fits tree7_8.graph univ 0 (rose [L, E, D]) := by
  exact Drawing.full tree7_8.graph
    (link (link (link (leaf 0) (link (leaf 4) (link (leaf 5)
      (leaf 6)))) (link (leaf 2) (leaf 3))) (leaf 1))
    (by decide +kernel)

theorem tree7_9_view : Fits tree7_9.graph univ 2 (rose [E, E, E]) := by
  exact Drawing.full tree7_9.graph
    (link (link (link (leaf 2) (link (leaf 0) (leaf 1))) (link
      (leaf 3) (leaf 4))) (link (leaf 5) (leaf 6)))
    (by decide +kernel)

theorem tree7_10_view : Fits tree7_10.graph univ 3 (rose [D, D]) := by
  exact Drawing.full tree7_10.graph
    (link (link (leaf 3) (link (leaf 2) (link (leaf 0) (leaf 1)))) (link
      (leaf 4) (link (leaf 5) (leaf 6))))
    (by decide +kernel)

theorem tree8_2_view : Fits tree8_2.graph univ 0 (rose [L, L, L, L, C]) := by
  exact Drawing.full tree8_2.graph
    (link (link (link (link (link (leaf 0) (link (link (leaf 5) (leaf 6))
      (leaf 7))) (leaf 1)) (leaf 2)) (leaf 3)) (leaf 4))
    (by decide +kernel)

theorem tree9_35_view : Fits tree9_35.graph univ 4 (rose [U, U]) := by
  exact Drawing.full tree9_35.graph
    (link (link (leaf 4) (link (leaf 3) (link (link (leaf 0) (leaf 1)) (leaf 2)))) (link
      (leaf 5) (link (link (leaf 6) (leaf 7)) (leaf 8))))
    (by decide +kernel)

theorem tree10_60_view : Fits tree10_60.graph univ 3 (rose [L, C, F]) := by
  exact Drawing.full tree10_60.graph
    (link (link (link (leaf 3) (link (link (leaf 5) (link (link (leaf 7) (leaf 8))
      (leaf 9))) (leaf 6))) (link (link (leaf 0) (leaf 1)) (leaf 2))) (leaf 4))
    (by decide +kernel)

theorem tree11_140_view : Fits tree11_140.graph univ 3 (rose [L, C, C, C]) := by
  exact Drawing.full tree11_140.graph
    (link (link (link (link (leaf 3) (link (link (leaf 0) (leaf 1)) (leaf 2))) (link (link
      (leaf 5) (leaf 6)) (leaf 7))) (link (link (leaf 8) (leaf 9)) (leaf 10))) (leaf 4))
    (by decide +kernel)

theorem edge_view : Fits edge.graph univ 0 (rose [L]) := by
  exact Drawing.full edge.graph
    (link (leaf 0) (leaf 1))
    (by decide +kernel)

theorem path3_view : Fits path3.graph univ 0 (rose [L, L]) := by
  exact Drawing.full path3.graph
    (link (link (leaf 0) (leaf 1)) (leaf 2))
    (by decide +kernel)

theorem path4_view : Fits path4.graph univ 0 (rose [L, E]) := by
  exact Drawing.full path4.graph
    (link (link (leaf 0) (link (leaf 1) (leaf 3))) (leaf 2))
    (by decide +kernel)

theorem star5_view : Fits star5.graph univ 0 (rose [L, L, L, L]) := by
  exact Drawing.full star5.graph
    (link (link (link (link (leaf 0) (leaf 1)) (leaf 2)) (leaf 3)) (leaf 4))
    (by decide +kernel)

theorem fork_view : Fits fork.graph univ 0 (rose [L, L, E]) := by
  exact Drawing.full fork.graph
    (link (link (link (leaf 0) (link (leaf 1) (leaf 4))) (leaf 2)) (leaf 3))
    (by decide +kernel)

theorem path5_view : Fits path5.graph univ 1 (rose [E, E]) := by
  exact Drawing.full path5.graph
    (link (link (leaf 1) (link (leaf 0) (leaf 2))) (link (leaf 3) (leaf 4)))
    (by decide +kernel)

end ScheduleCollusion.Tree
