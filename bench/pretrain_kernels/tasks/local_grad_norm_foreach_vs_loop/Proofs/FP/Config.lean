import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.IO
namespace VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

abbrev io (α : Type) := VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.IO.FP.io α
abbrev admissible {α : Type} := @VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.IO.FP.admissible α
structure Capacity (bounds : RegionName → Nat) : Prop where
  b0 : 16384≤bounds "input0"
  b1 : 32≤bounds "out"
  b2 : 512≤bounds "vto_copy"
  b3 : 1≤bounds "vlinalg_vector_norm"
  b4 : 512≤bounds "vto_copy_1"
  b5 : 1≤bounds "vlinalg_vector_norm_1"
  b6 : 512≤bounds "vto_copy_2"
  b7 : 1≤bounds "vlinalg_vector_norm_2"
  b8 : 512≤bounds "vto_copy_3"
  b9 : 1≤bounds "vlinalg_vector_norm_3"
  b10 : 512≤bounds "vto_copy_4"
  b11 : 1≤bounds "vlinalg_vector_norm_4"
  b12 : 512≤bounds "vto_copy_5"
  b13 : 1≤bounds "vlinalg_vector_norm_5"
  b14 : 512≤bounds "vto_copy_6"
  b15 : 1≤bounds "vlinalg_vector_norm_6"
  b16 : 512≤bounds "vto_copy_7"
  b17 : 1≤bounds "vlinalg_vector_norm_7"
  b18 : 512≤bounds "vto_copy_8"
  b19 : 1≤bounds "vlinalg_vector_norm_8"
  b20 : 512≤bounds "vto_copy_9"
  b21 : 1≤bounds "vlinalg_vector_norm_9"
  b22 : 512≤bounds "vto_copy_10"
  b23 : 1≤bounds "vlinalg_vector_norm_10"
  b24 : 512≤bounds "vto_copy_11"
  b25 : 1≤bounds "vlinalg_vector_norm_11"
  b26 : 512≤bounds "vto_copy_12"
  b27 : 1≤bounds "vlinalg_vector_norm_12"
  b28 : 512≤bounds "vto_copy_13"
  b29 : 1≤bounds "vlinalg_vector_norm_13"
  b30 : 512≤bounds "vto_copy_14"
  b31 : 1≤bounds "vlinalg_vector_norm_14"
  b32 : 512≤bounds "vto_copy_15"
  b33 : 1≤bounds "vlinalg_vector_norm_15"
  b34 : 512≤bounds "vto_copy_16"
  b35 : 1≤bounds "vlinalg_vector_norm_16"
  b36 : 512≤bounds "vto_copy_17"
  b37 : 1≤bounds "vlinalg_vector_norm_17"
  b38 : 512≤bounds "vto_copy_18"
  b39 : 1≤bounds "vlinalg_vector_norm_18"
  b40 : 512≤bounds "vto_copy_19"
  b41 : 1≤bounds "vlinalg_vector_norm_19"
  b42 : 512≤bounds "vto_copy_20"
  b43 : 1≤bounds "vlinalg_vector_norm_20"
  b44 : 512≤bounds "vto_copy_21"
  b45 : 1≤bounds "vlinalg_vector_norm_21"
  b46 : 512≤bounds "vto_copy_22"
  b47 : 1≤bounds "vlinalg_vector_norm_22"
  b48 : 512≤bounds "vto_copy_23"
  b49 : 1≤bounds "vlinalg_vector_norm_23"
  b50 : 512≤bounds "vto_copy_24"
  b51 : 1≤bounds "vlinalg_vector_norm_24"
  b52 : 512≤bounds "vto_copy_25"
  b53 : 1≤bounds "vlinalg_vector_norm_25"
  b54 : 512≤bounds "vto_copy_26"
  b55 : 1≤bounds "vlinalg_vector_norm_26"
  b56 : 512≤bounds "vto_copy_27"
  b57 : 1≤bounds "vlinalg_vector_norm_27"
  b58 : 512≤bounds "vto_copy_28"
  b59 : 1≤bounds "vlinalg_vector_norm_28"
  b60 : 512≤bounds "vto_copy_29"
  b61 : 1≤bounds "vlinalg_vector_norm_29"
  b62 : 512≤bounds "vto_copy_30"
  b63 : 1≤bounds "vlinalg_vector_norm_30"
  b64 : 512≤bounds "vto_copy_31"
  b65 : 1≤bounds "vlinalg_vector_norm_31"
  b66 : 32≤bounds "vstack"
  b67 : 32≤bounds "vto_copy_32"
  b68 : 512≤bounds "candidate_vto_copy"
  b69 : 512≤bounds "candidate_vto_copy_1"
  b70 : 512≤bounds "candidate_vto_copy_2"
  b71 : 512≤bounds "candidate_vto_copy_3"
  b72 : 512≤bounds "candidate_vto_copy_4"
  b73 : 512≤bounds "candidate_vto_copy_5"
  b74 : 512≤bounds "candidate_vto_copy_6"
  b75 : 512≤bounds "candidate_vto_copy_7"
  b76 : 512≤bounds "candidate_vto_copy_8"
  b77 : 512≤bounds "candidate_vto_copy_9"
  b78 : 512≤bounds "candidate_vto_copy_10"
  b79 : 512≤bounds "candidate_vto_copy_11"
  b80 : 512≤bounds "candidate_vto_copy_12"
  b81 : 512≤bounds "candidate_vto_copy_13"
  b82 : 512≤bounds "candidate_vto_copy_14"
  b83 : 512≤bounds "candidate_vto_copy_15"
  b84 : 512≤bounds "candidate_vto_copy_16"
  b85 : 512≤bounds "candidate_vto_copy_17"
  b86 : 512≤bounds "candidate_vto_copy_18"
  b87 : 512≤bounds "candidate_vto_copy_19"
  b88 : 512≤bounds "candidate_vto_copy_20"
  b89 : 512≤bounds "candidate_vto_copy_21"
  b90 : 512≤bounds "candidate_vto_copy_22"
  b91 : 512≤bounds "candidate_vto_copy_23"
  b92 : 512≤bounds "candidate_vto_copy_24"
  b93 : 512≤bounds "candidate_vto_copy_25"
  b94 : 512≤bounds "candidate_vto_copy_26"
  b95 : 512≤bounds "candidate_vto_copy_27"
  b96 : 512≤bounds "candidate_vto_copy_28"
  b97 : 512≤bounds "candidate_vto_copy_29"
  b98 : 512≤bounds "candidate_vto_copy_30"
  b99 : 512≤bounds "candidate_vto_copy_31"
  b100 : 1≤bounds "candidate_vlinalg_vector_norm"
  b101 : 1≤bounds "candidate_vlinalg_vector_norm_1"
  b102 : 1≤bounds "candidate_vlinalg_vector_norm_2"
  b103 : 1≤bounds "candidate_vlinalg_vector_norm_3"
  b104 : 1≤bounds "candidate_vlinalg_vector_norm_4"
  b105 : 1≤bounds "candidate_vlinalg_vector_norm_5"
  b106 : 1≤bounds "candidate_vlinalg_vector_norm_6"
  b107 : 1≤bounds "candidate_vlinalg_vector_norm_7"
  b108 : 1≤bounds "candidate_vlinalg_vector_norm_8"
  b109 : 1≤bounds "candidate_vlinalg_vector_norm_9"
  b110 : 1≤bounds "candidate_vlinalg_vector_norm_10"
  b111 : 1≤bounds "candidate_vlinalg_vector_norm_11"
  b112 : 1≤bounds "candidate_vlinalg_vector_norm_12"
  b113 : 1≤bounds "candidate_vlinalg_vector_norm_13"
  b114 : 1≤bounds "candidate_vlinalg_vector_norm_14"
  b115 : 1≤bounds "candidate_vlinalg_vector_norm_15"
  b116 : 1≤bounds "candidate_vlinalg_vector_norm_16"
  b117 : 1≤bounds "candidate_vlinalg_vector_norm_17"
  b118 : 1≤bounds "candidate_vlinalg_vector_norm_18"
  b119 : 1≤bounds "candidate_vlinalg_vector_norm_19"
  b120 : 1≤bounds "candidate_vlinalg_vector_norm_20"
  b121 : 1≤bounds "candidate_vlinalg_vector_norm_21"
  b122 : 1≤bounds "candidate_vlinalg_vector_norm_22"
  b123 : 1≤bounds "candidate_vlinalg_vector_norm_23"
  b124 : 1≤bounds "candidate_vlinalg_vector_norm_24"
  b125 : 1≤bounds "candidate_vlinalg_vector_norm_25"
  b126 : 1≤bounds "candidate_vlinalg_vector_norm_26"
  b127 : 1≤bounds "candidate_vlinalg_vector_norm_27"
  b128 : 1≤bounds "candidate_vlinalg_vector_norm_28"
  b129 : 1≤bounds "candidate_vlinalg_vector_norm_29"
  b130 : 1≤bounds "candidate_vlinalg_vector_norm_30"
  b131 : 1≤bounds "candidate_vlinalg_vector_norm_31"
  b132 : 32≤bounds "candidate_vstack"
  b133 : 32≤bounds "candidate_vto_copy_32"
  b134 : 32≤bounds "candidate_vcat"

theorem capacity_io {α : Type} (vals : (io α).Inputs) (bounds : RegionName → Nat)
    (bounded : (io α).InBounds bounds vals) : Capacity bounds := by
  constructor
  · apply bound_of_lanes (n := 16384)
    intro i
    have h : TileShape.linearIndex [16384] (i,PUnit.unit)<bounds "input0" :=
      bounded.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 32)
    intro i
    have h : TileShape.linearIndex [32] (i,PUnit.unit)<bounds "out" :=
      bounded.2.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy" :=
      bounded.2.2.2 (0 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm" :=
      bounded.2.2.2 (1 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_1" :=
      bounded.2.2.2 (2 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_1" :=
      bounded.2.2.2 (3 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_2" :=
      bounded.2.2.2 (4 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_2" :=
      bounded.2.2.2 (5 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_3" :=
      bounded.2.2.2 (6 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_3" :=
      bounded.2.2.2 (7 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_4" :=
      bounded.2.2.2 (8 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_4" :=
      bounded.2.2.2 (9 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_5" :=
      bounded.2.2.2 (10 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_5" :=
      bounded.2.2.2 (11 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_6" :=
      bounded.2.2.2 (12 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_6" :=
      bounded.2.2.2 (13 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_7" :=
      bounded.2.2.2 (14 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_7" :=
      bounded.2.2.2 (15 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_8" :=
      bounded.2.2.2 (16 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_8" :=
      bounded.2.2.2 (17 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_9" :=
      bounded.2.2.2 (18 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_9" :=
      bounded.2.2.2 (19 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_10" :=
      bounded.2.2.2 (20 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_10" :=
      bounded.2.2.2 (21 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_11" :=
      bounded.2.2.2 (22 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_11" :=
      bounded.2.2.2 (23 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_12" :=
      bounded.2.2.2 (24 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_12" :=
      bounded.2.2.2 (25 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_13" :=
      bounded.2.2.2 (26 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_13" :=
      bounded.2.2.2 (27 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_14" :=
      bounded.2.2.2 (28 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_14" :=
      bounded.2.2.2 (29 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_15" :=
      bounded.2.2.2 (30 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_15" :=
      bounded.2.2.2 (31 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_16" :=
      bounded.2.2.2 (32 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_16" :=
      bounded.2.2.2 (33 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_17" :=
      bounded.2.2.2 (34 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_17" :=
      bounded.2.2.2 (35 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_18" :=
      bounded.2.2.2 (36 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_18" :=
      bounded.2.2.2 (37 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_19" :=
      bounded.2.2.2 (38 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_19" :=
      bounded.2.2.2 (39 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_20" :=
      bounded.2.2.2 (40 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_20" :=
      bounded.2.2.2 (41 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_21" :=
      bounded.2.2.2 (42 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_21" :=
      bounded.2.2.2 (43 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_22" :=
      bounded.2.2.2 (44 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_22" :=
      bounded.2.2.2 (45 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_23" :=
      bounded.2.2.2 (46 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_23" :=
      bounded.2.2.2 (47 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_24" :=
      bounded.2.2.2 (48 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_24" :=
      bounded.2.2.2 (49 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_25" :=
      bounded.2.2.2 (50 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_25" :=
      bounded.2.2.2 (51 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_26" :=
      bounded.2.2.2 (52 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_26" :=
      bounded.2.2.2 (53 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_27" :=
      bounded.2.2.2 (54 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_27" :=
      bounded.2.2.2 (55 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_28" :=
      bounded.2.2.2 (56 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_28" :=
      bounded.2.2.2 (57 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_29" :=
      bounded.2.2.2 (58 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_29" :=
      bounded.2.2.2 (59 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_30" :=
      bounded.2.2.2 (60 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_30" :=
      bounded.2.2.2 (61 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "vto_copy_31" :=
      bounded.2.2.2 (62 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "vlinalg_vector_norm_31" :=
      bounded.2.2.2 (63 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 32)
    intro i
    have h : TileShape.linearIndex [32] (i,PUnit.unit)<bounds "vstack" :=
      bounded.2.2.2 (64 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 32)
    intro i
    have h : TileShape.linearIndex [32] (i,PUnit.unit)<bounds "vto_copy_32" :=
      bounded.2.2.2 (65 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy" :=
      bounded.2.2.2 (66 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_1" :=
      bounded.2.2.2 (67 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_2" :=
      bounded.2.2.2 (68 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_3" :=
      bounded.2.2.2 (69 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_4" :=
      bounded.2.2.2 (70 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_5" :=
      bounded.2.2.2 (71 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_6" :=
      bounded.2.2.2 (72 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_7" :=
      bounded.2.2.2 (73 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_8" :=
      bounded.2.2.2 (74 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_9" :=
      bounded.2.2.2 (75 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_10" :=
      bounded.2.2.2 (76 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_11" :=
      bounded.2.2.2 (77 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_12" :=
      bounded.2.2.2 (78 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_13" :=
      bounded.2.2.2 (79 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_14" :=
      bounded.2.2.2 (80 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_15" :=
      bounded.2.2.2 (81 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_16" :=
      bounded.2.2.2 (82 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_17" :=
      bounded.2.2.2 (83 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_18" :=
      bounded.2.2.2 (84 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_19" :=
      bounded.2.2.2 (85 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_20" :=
      bounded.2.2.2 (86 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_21" :=
      bounded.2.2.2 (87 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_22" :=
      bounded.2.2.2 (88 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_23" :=
      bounded.2.2.2 (89 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_24" :=
      bounded.2.2.2 (90 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_25" :=
      bounded.2.2.2 (91 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_26" :=
      bounded.2.2.2 (92 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_27" :=
      bounded.2.2.2 (93 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_28" :=
      bounded.2.2.2 (94 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_29" :=
      bounded.2.2.2 (95 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_30" :=
      bounded.2.2.2 (96 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 512)
    intro i
    have h : TileShape.linearIndex [512] (i,PUnit.unit)<bounds "candidate_vto_copy_31" :=
      bounded.2.2.2 (97 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm" :=
      bounded.2.2.2 (98 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_1" :=
      bounded.2.2.2 (99 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_2" :=
      bounded.2.2.2 (100 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_3" :=
      bounded.2.2.2 (101 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_4" :=
      bounded.2.2.2 (102 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_5" :=
      bounded.2.2.2 (103 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_6" :=
      bounded.2.2.2 (104 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_7" :=
      bounded.2.2.2 (105 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_8" :=
      bounded.2.2.2 (106 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_9" :=
      bounded.2.2.2 (107 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_10" :=
      bounded.2.2.2 (108 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_11" :=
      bounded.2.2.2 (109 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_12" :=
      bounded.2.2.2 (110 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_13" :=
      bounded.2.2.2 (111 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_14" :=
      bounded.2.2.2 (112 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_15" :=
      bounded.2.2.2 (113 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_16" :=
      bounded.2.2.2 (114 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_17" :=
      bounded.2.2.2 (115 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_18" :=
      bounded.2.2.2 (116 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_19" :=
      bounded.2.2.2 (117 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_20" :=
      bounded.2.2.2 (118 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_21" :=
      bounded.2.2.2 (119 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_22" :=
      bounded.2.2.2 (120 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_23" :=
      bounded.2.2.2 (121 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_24" :=
      bounded.2.2.2 (122 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_25" :=
      bounded.2.2.2 (123 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_26" :=
      bounded.2.2.2 (124 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_27" :=
      bounded.2.2.2 (125 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_28" :=
      bounded.2.2.2 (126 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_29" :=
      bounded.2.2.2 (127 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_30" :=
      bounded.2.2.2 (128 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 1)
    intro i
    have h : TileShape.linearIndex [1] (i,PUnit.unit)<bounds "candidate_vlinalg_vector_norm_31" :=
      bounded.2.2.2 (129 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 32)
    intro i
    have h : TileShape.linearIndex [32] (i,PUnit.unit)<bounds "candidate_vstack" :=
      bounded.2.2.2 (130 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 32)
    intro i
    have h : TileShape.linearIndex [32] (i,PUnit.unit)<bounds "candidate_vto_copy_32" :=
      bounded.2.2.2 (131 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  · apply bound_of_lanes (n := 32)
    intro i
    have h : TileShape.linearIndex [32] (i,PUnit.unit)<bounds "candidate_vcat" :=
      bounded.2.2.2 (132 : Fin 133) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

#axiomsClean capacity_io

end
end VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
