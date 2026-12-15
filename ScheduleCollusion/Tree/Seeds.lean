module

public import ScheduleCollusion.Tree.Data

/-!
# Finite tree certificate checks

Each block inspects at most 32 orientations in the kernel.
-/

public section

namespace ScheduleCollusion.Tree

/-- All orientations of the tree with parent array [0, 0, 0]. -/
theorem join0_checked : join0.check = true := by
  decide +kernel

/-- All orientations of the tree with parent array [0, 1, 1, 3, 3]. -/
theorem join1_checked : join1.check = true := by
  decide +kernel

private theorem join2_b0 : join2.block 0 = true := by
  decide +kernel

private theorem join2_b1 : join2.block 1 = true := by
  decide +kernel

/-- All orientations of the tree with parent array [0, 1, 1, 0, 4, 4]. -/
theorem join2_checked : join2.check = true := by
  change join2.batches 2 = true
  simp only [Table.batches, Bool.and_true,
    join2_b0, join2_b1]
  decide +kernel

/-- All orientations of the tree with parent array [0, 0, 0, 3, 3]. -/
theorem join3_checked : join3.check = true := by
  decide +kernel

/-- All orientations of the tree with parent array [0, 0, 0, 0, 0]. -/
theorem tree6_0_checked : tree6_0.check = true := by
  decide +kernel

private theorem tree7_4_b0 : tree7_4.block 0 = true := by
  decide +kernel

private theorem tree7_4_b1 : tree7_4.block 1 = true := by
  decide +kernel

/-- All orientations of the tree with parent array [0, 0, 0, 3, 0, 5]. -/
theorem tree7_4_checked : tree7_4.check = true := by
  change tree7_4.batches 2 = true
  simp only [Table.batches, Bool.and_true,
    tree7_4_b0, tree7_4_b1]
  decide +kernel

private theorem tree7_7_b0 : tree7_7.block 0 = true := by
  decide +kernel

private theorem tree7_7_b1 : tree7_7.block 1 = true := by
  decide +kernel

/-- All orientations of the tree with parent array [0, 0, 0, 3, 4, 5]. -/
theorem tree7_7_checked : tree7_7.check = true := by
  change tree7_7.batches 2 = true
  simp only [Table.batches, Bool.and_true,
    tree7_7_b0, tree7_7_b1]
  decide +kernel

private theorem tree7_8_b0 : tree7_8.block 0 = true := by
  decide +kernel

private theorem tree7_8_b1 : tree7_8.block 1 = true := by
  decide +kernel

/-- All orientations of the tree with parent array [0, 0, 2, 0, 4, 5]. -/
theorem tree7_8_checked : tree7_8.check = true := by
  change tree7_8.batches 2 = true
  simp only [Table.batches, Bool.and_true,
    tree7_8_b0, tree7_8_b1]
  decide +kernel

private theorem tree7_9_b0 : tree7_9.block 0 = true := by
  decide +kernel

private theorem tree7_9_b1 : tree7_9.block 1 = true := by
  decide +kernel

/-- All orientations of the tree with parent array [0, 0, 2, 3, 2, 5]. -/
theorem tree7_9_checked : tree7_9.check = true := by
  change tree7_9.batches 2 = true
  simp only [Table.batches, Bool.and_true,
    tree7_9_b0, tree7_9_b1]
  decide +kernel

private theorem tree7_10_b0 : tree7_10.block 0 = true := by
  decide +kernel

private theorem tree7_10_b1 : tree7_10.block 1 = true := by
  decide +kernel

/-- All orientations of the tree with parent array [0, 0, 2, 3, 4, 5]. -/
theorem tree7_10_checked : tree7_10.check = true := by
  change tree7_10.batches 2 = true
  simp only [Table.batches, Bool.and_true,
    tree7_10_b0, tree7_10_b1]
  decide +kernel

private theorem tree8_2_b0 : tree8_2.block 0 = true := by
  decide +kernel

private theorem tree8_2_b1 : tree8_2.block 1 = true := by
  decide +kernel

private theorem tree8_2_b2 : tree8_2.block 2 = true := by
  decide +kernel

private theorem tree8_2_b3 : tree8_2.block 3 = true := by
  decide +kernel

/-- All orientations of the tree with parent array [0, 0, 0, 0, 0, 5, 5]. -/
theorem tree8_2_checked : tree8_2.check = true := by
  change tree8_2.batches 4 = true
  simp only [Table.batches, Bool.and_true,
    tree8_2_b0, tree8_2_b1, tree8_2_b2, tree8_2_b3]
  decide +kernel

private theorem tree9_35_b0 : tree9_35.block 0 = true := by
  decide +kernel

private theorem tree9_35_b1 : tree9_35.block 1 = true := by
  decide +kernel

private theorem tree9_35_b2 : tree9_35.block 2 = true := by
  decide +kernel

private theorem tree9_35_b3 : tree9_35.block 3 = true := by
  decide +kernel

private theorem tree9_35_b4 : tree9_35.block 4 = true := by
  decide +kernel

private theorem tree9_35_b5 : tree9_35.block 5 = true := by
  decide +kernel

private theorem tree9_35_b6 : tree9_35.block 6 = true := by
  decide +kernel

private theorem tree9_35_b7 : tree9_35.block 7 = true := by
  decide +kernel

/-- All orientations of the tree with parent array [0, 0, 0, 3, 4, 5, 6, 6]. -/
theorem tree9_35_checked : tree9_35.check = true := by
  change tree9_35.batches 8 = true
  simp only [Table.batches, Bool.and_true,
    tree9_35_b0, tree9_35_b1, tree9_35_b2, tree9_35_b3, tree9_35_b4,
    tree9_35_b5, tree9_35_b6, tree9_35_b7]
  decide +kernel

private theorem tree10_60_b0 : tree10_60.block 0 = true := by
  decide +kernel

private theorem tree10_60_b1 : tree10_60.block 1 = true := by
  decide +kernel

private theorem tree10_60_b2 : tree10_60.block 2 = true := by
  decide +kernel

private theorem tree10_60_b3 : tree10_60.block 3 = true := by
  decide +kernel

private theorem tree10_60_b4 : tree10_60.block 4 = true := by
  decide +kernel

private theorem tree10_60_b5 : tree10_60.block 5 = true := by
  decide +kernel

private theorem tree10_60_b6 : tree10_60.block 6 = true := by
  decide +kernel

private theorem tree10_60_b7 : tree10_60.block 7 = true := by
  decide +kernel

private theorem tree10_60_b8 : tree10_60.block 8 = true := by
  decide +kernel

private theorem tree10_60_b9 : tree10_60.block 9 = true := by
  decide +kernel

private theorem tree10_60_b10 : tree10_60.block 10 = true := by
  decide +kernel

private theorem tree10_60_b11 : tree10_60.block 11 = true := by
  decide +kernel

private theorem tree10_60_b12 : tree10_60.block 12 = true := by
  decide +kernel

private theorem tree10_60_b13 : tree10_60.block 13 = true := by
  decide +kernel

private theorem tree10_60_b14 : tree10_60.block 14 = true := by
  decide +kernel

private theorem tree10_60_b15 : tree10_60.block 15 = true := by
  decide +kernel

/-- All orientations of the tree with parent array [0, 0, 0, 3, 3, 5, 5, 7, 7]. -/
theorem tree10_60_checked : tree10_60.check = true := by
  change tree10_60.batches 16 = true
  simp only [Table.batches, Bool.and_true,
    tree10_60_b0, tree10_60_b1, tree10_60_b2, tree10_60_b3, tree10_60_b4,
    tree10_60_b5, tree10_60_b6, tree10_60_b7, tree10_60_b8, tree10_60_b9,
    tree10_60_b10, tree10_60_b11, tree10_60_b12, tree10_60_b13, tree10_60_b14,
    tree10_60_b15]
  decide +kernel

private theorem tree11_140_b0 : tree11_140.block 0 = true := by
  decide +kernel

private theorem tree11_140_b1 : tree11_140.block 1 = true := by
  decide +kernel

private theorem tree11_140_b2 : tree11_140.block 2 = true := by
  decide +kernel

private theorem tree11_140_b3 : tree11_140.block 3 = true := by
  decide +kernel

private theorem tree11_140_b4 : tree11_140.block 4 = true := by
  decide +kernel

private theorem tree11_140_b5 : tree11_140.block 5 = true := by
  decide +kernel

private theorem tree11_140_b6 : tree11_140.block 6 = true := by
  decide +kernel

private theorem tree11_140_b7 : tree11_140.block 7 = true := by
  decide +kernel

private theorem tree11_140_b8 : tree11_140.block 8 = true := by
  decide +kernel

private theorem tree11_140_b9 : tree11_140.block 9 = true := by
  decide +kernel

private theorem tree11_140_b10 : tree11_140.block 10 = true := by
  decide +kernel

private theorem tree11_140_b11 : tree11_140.block 11 = true := by
  decide +kernel

private theorem tree11_140_b12 : tree11_140.block 12 = true := by
  decide +kernel

private theorem tree11_140_b13 : tree11_140.block 13 = true := by
  decide +kernel

private theorem tree11_140_b14 : tree11_140.block 14 = true := by
  decide +kernel

private theorem tree11_140_b15 : tree11_140.block 15 = true := by
  decide +kernel

private theorem tree11_140_b16 : tree11_140.block 16 = true := by
  decide +kernel

private theorem tree11_140_b17 : tree11_140.block 17 = true := by
  decide +kernel

private theorem tree11_140_b18 : tree11_140.block 18 = true := by
  decide +kernel

private theorem tree11_140_b19 : tree11_140.block 19 = true := by
  decide +kernel

private theorem tree11_140_b20 : tree11_140.block 20 = true := by
  decide +kernel

private theorem tree11_140_b21 : tree11_140.block 21 = true := by
  decide +kernel

private theorem tree11_140_b22 : tree11_140.block 22 = true := by
  decide +kernel

private theorem tree11_140_b23 : tree11_140.block 23 = true := by
  decide +kernel

private theorem tree11_140_b24 : tree11_140.block 24 = true := by
  decide +kernel

private theorem tree11_140_b25 : tree11_140.block 25 = true := by
  decide +kernel

private theorem tree11_140_b26 : tree11_140.block 26 = true := by
  decide +kernel

private theorem tree11_140_b27 : tree11_140.block 27 = true := by
  decide +kernel

private theorem tree11_140_b28 : tree11_140.block 28 = true := by
  decide +kernel

private theorem tree11_140_b29 : tree11_140.block 29 = true := by
  decide +kernel

private theorem tree11_140_b30 : tree11_140.block 30 = true := by
  decide +kernel

private theorem tree11_140_b31 : tree11_140.block 31 = true := by
  decide +kernel

/-- All orientations of the tree with parent array [0, 0, 0, 3, 3, 5, 5, 3, 8, 8]. -/
theorem tree11_140_checked : tree11_140.check = true := by
  change tree11_140.batches 32 = true
  simp only [Table.batches, Bool.and_true,
    tree11_140_b0, tree11_140_b1, tree11_140_b2, tree11_140_b3, tree11_140_b4,
    tree11_140_b5, tree11_140_b6, tree11_140_b7, tree11_140_b8, tree11_140_b9,
    tree11_140_b10, tree11_140_b11, tree11_140_b12, tree11_140_b13, tree11_140_b14,
    tree11_140_b15, tree11_140_b16, tree11_140_b17, tree11_140_b18, tree11_140_b19,
    tree11_140_b20, tree11_140_b21, tree11_140_b22, tree11_140_b23, tree11_140_b24,
    tree11_140_b25, tree11_140_b26, tree11_140_b27, tree11_140_b28, tree11_140_b29,
    tree11_140_b30, tree11_140_b31]
  decide +kernel

/-- All orientations of the tree with parent array [0]. -/
theorem edge_checked : edge.check = true := by
  decide +kernel

/-- All orientations of the tree with parent array [0, 0]. -/
theorem path3_checked : path3.check = true := by
  decide +kernel

/-- Matching lower bound for path3. -/
theorem path3_dual : path3.checkDual = true := by
  decide +kernel

/-- All orientations of the tree with parent array [0, 0, 1]. -/
theorem path4_checked : path4.check = true := by
  decide +kernel

/-- All orientations of the tree with parent array [0, 0, 0, 0]. -/
theorem star5_checked : star5.check = true := by
  decide +kernel

/-- All orientations of the tree with parent array [0, 0, 0, 1]. -/
theorem fork_checked : fork.check = true := by
  decide +kernel

/-- Matching lower bound for fork. -/
theorem fork_dual : fork.checkDual = true := by
  decide +kernel

/-- All orientations of the tree with parent array [0, 0, 1, 3]. -/
theorem path5_checked : path5.check = true := by
  decide +kernel

/-- Matching lower bound for path5. -/
theorem path5_dual : path5.checkDual = true := by
  decide +kernel

end ScheduleCollusion.Tree
