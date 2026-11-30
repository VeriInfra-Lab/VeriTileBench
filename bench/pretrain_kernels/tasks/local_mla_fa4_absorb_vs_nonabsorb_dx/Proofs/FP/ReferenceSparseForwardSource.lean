import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseUpstream
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.ReferenceSparseForwardSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace append)
open local_mla_fa4_hd256_absorb_wgrad.RenamingTable (equivalence)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
set_option linter.unnecessarySimpa false

abbrev donor := local_mla_fa4_absorb_vs_nonabsorb_wgrad.Kernels.original.surfaceBody
abbrev body := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseUpstream.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (code : List ComputeStmt) (offset count : Nat) := (code.drop offset).take count

private def registers : List (RegName × RegName) :=
  []

private def regions : List (RegionName × RegionName) :=
  [("vto_copy_16", "vto_copy_5"),
   ("vto_copy_17", "vto_copy_16"),
   ("vto_copy_18", "vto_copy_17"),
   ("vto_copy_19", "vto_copy_18"),
   ("vto_copy_20", "vto_copy_19"),
   ("vto_copy_21", "vto_copy_20"),
   ("vto_copy_22", "vto_copy_21"),
   ("vto_copy_23", "vto_copy_22"),
   ("vto_copy_24", "vto_copy_23"),
   ("vto_copy_25", "vto_copy_24"),
   ("vto_copy_26", "vto_copy_25"),
   ("vto_copy_27", "vto_copy_26"),
   ("vto_copy_5", "vto_copy_27")]

def names : Renaming :=
  ⟨equivalence registers (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["input0", "input1", "vadd_2", "vadd_3", "vadd_4", "vadd_5", "vadd_6", "vadd_7", "vbmm", "vbmm_1", "vbmm_2", "vbmm_4", "vbmm_6", "vbmm_7", "vbmm_8", "vcat", "vcat_1", "vcat_2", "vcat_3", "vgt", "vgt_1", "vmasked_fill_2", "vmasked_fill_3", "vmasked_fill_4", "vmean", "vmean_1", "vmm", "vmm_1", "vmm_2", "vmm_4", "vmul_10", "vmul_11", "vmul_12", "vmul_13", "vmul_14", "vmul_15", "vmul_16", "vmul_17", "vmul_18", "vmul_19", "vmul_20", "vmul_21", "vmul_7", "vmul_8", "vmul_9", "vpow_1", "vpow_2", "vrsqrt", "vrsqrt_1", "vsoftmax", "vsoftmax_1", "vsoftmax_backward_data", "vsub", "vsub_1", "vsub_2", "vsub_3", "vto_copy", "vto_copy_1", "vto_copy_16", "vto_copy_17", "vto_copy_18", "vto_copy_19", "vto_copy_2", "vto_copy_20", "vto_copy_21", "vto_copy_22", "vto_copy_23", "vto_copy_24", "vto_copy_25", "vto_copy_26", "vto_copy_27", "vto_copy_3", "vto_copy_4", "vto_copy_6"]

private theorem capacity (r : RegionName) (inside : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r inside)

private theorem join {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons head _ tail => exact .cons head tail

private theorem adjacent (code : List ComputeStmt) (start first last : Nat) :
    slice code start first ++ slice code (start + first) last = slice code start (first + last) := by
  simp only [slice, List.take_add, List.drop_drop]

attribute [local irreducible] Transfers

private theorem binds0 :
    ProgramCorrespondence names (slice donor 80 14) (slice body 80 14) := by
  prove_gradient_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 80 14) := by
  prove_bound_transfer capacity

private theorem binds1 :
    ProgramCorrespondence names (slice donor 94 14) (slice body 94 14) := by
  prove_gradient_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 94 14) := by
  prove_bound_transfer capacity

private theorem binds2 :
    ProgramCorrespondence names (slice donor 108 14) (slice body 108 14) := by
  prove_gradient_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 108 14) := by
  prove_bound_transfer capacity

private theorem binds3 :
    ProgramCorrespondence names (slice donor 122 14) (slice body 122 14) := by
  prove_gradient_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 122 14) := by
  prove_bound_transfer capacity

private theorem binds4 :
    ProgramCorrespondence names (slice donor 136 14) (slice body 136 14) := by
  prove_gradient_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 136 14) := by
  prove_bound_transfer capacity

private theorem binds5 :
    ProgramCorrespondence names (slice donor 150 14) (slice body 150 14) := by
  prove_gradient_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 150 14) := by
  prove_bound_transfer capacity

private theorem binds6 :
    ProgramCorrespondence names (slice donor 164 14) (slice body 164 14) := by
  prove_gradient_correspondence

private theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 164 14) := by
  prove_bound_transfer capacity

private theorem binds7 :
    ProgramCorrespondence names (slice donor 178 14) (slice body 178 14) := by
  prove_gradient_correspondence

private theorem bounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 178 14) := by
  prove_bound_transfer capacity

private theorem binds8 :
    ProgramCorrespondence names (slice donor 192 14) (slice body 192 14) := by
  prove_gradient_correspondence

private theorem bounds8 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 192 14) := by
  prove_bound_transfer capacity

private theorem binds9 :
    ProgramCorrespondence names (slice donor 206 14) (slice body 206 14) := by
  prove_gradient_correspondence

private theorem bounds9 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 206 14) := by
  prove_bound_transfer capacity

private theorem binds10 :
    ProgramCorrespondence names (slice donor 220 14) (slice body 220 14) := by
  prove_gradient_correspondence

private theorem bounds10 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 220 14) := by
  prove_bound_transfer capacity

private theorem binds11 :
    ProgramCorrespondence names (slice donor 234 14) (slice body 234 14) := by
  prove_gradient_correspondence

private theorem bounds11 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 234 14) := by
  prove_bound_transfer capacity

private theorem binds12 :
    ProgramCorrespondence names (slice donor 248 14) (slice body 248 14) := by
  prove_gradient_correspondence

private theorem bounds12 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 248 14) := by
  prove_bound_transfer capacity

private theorem binds13 :
    ProgramCorrespondence names (slice donor 262 14) (slice body 262 14) := by
  prove_gradient_correspondence

private theorem bounds13 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 262 14) := by
  prove_bound_transfer capacity

private theorem binds14 :
    ProgramCorrespondence names (slice donor 276 14) (slice body 276 14) := by
  prove_gradient_correspondence

private theorem bounds14 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 276 14) := by
  prove_bound_transfer capacity

private theorem binds15 :
    ProgramCorrespondence names (slice donor 290 14) (slice body 290 14) := by
  prove_gradient_correspondence

private theorem bounds15 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 290 14) := by
  prove_bound_transfer capacity

private theorem binds16 :
    ProgramCorrespondence names (slice donor 304 14) (slice body 304 14) := by
  prove_gradient_correspondence

private theorem bounds16 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 304 14) := by
  prove_bound_transfer capacity

private theorem binds17 :
    ProgramCorrespondence names (slice donor 318 14) (slice body 318 14) := by
  prove_gradient_correspondence

private theorem bounds17 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 318 14) := by
  prove_bound_transfer capacity

private theorem binds18 :
    ProgramCorrespondence names (slice donor 332 14) (slice body 332 14) := by
  prove_gradient_correspondence

private theorem bounds18 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 332 14) := by
  prove_bound_transfer capacity

private theorem binds19 :
    ProgramCorrespondence names (slice donor 346 14) (slice body 346 14) := by
  prove_gradient_correspondence

private theorem bounds19 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 346 14) := by
  prove_bound_transfer capacity

private theorem binds20 :
    ProgramCorrespondence names (slice donor 360 14) (slice body 360 14) := by
  prove_gradient_correspondence

private theorem bounds20 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 360 14) := by
  prove_bound_transfer capacity

private theorem binds21 :
    ProgramCorrespondence names (slice donor 374 14) (slice body 374 14) := by
  prove_gradient_correspondence

private theorem bounds21 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 374 14) := by
  prove_bound_transfer capacity

private theorem binds22 :
    ProgramCorrespondence names (slice donor 388 14) (slice body 388 14) := by
  prove_gradient_correspondence

private theorem bounds22 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 388 14) := by
  prove_bound_transfer capacity

private theorem binds23 :
    ProgramCorrespondence names (slice donor 402 14) (slice body 402 14) := by
  prove_gradient_correspondence

private theorem bounds23 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 402 14) := by
  prove_bound_transfer capacity

private theorem binds24 :
    ProgramCorrespondence names (slice donor 416 7) (slice body 416 7) := by
  prove_gradient_correspondence

private theorem bounds24 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 416 7) := by
  prove_bound_transfer capacity

private theorem partition (program : List ComputeStmt) :
    List.append (slice program 80 14) (List.append (slice program 94 14) (List.append (slice program 108 14) (List.append (slice program 122 14) (List.append (slice program 136 14) (List.append (slice program 150 14) (List.append (slice program 164 14) (List.append (slice program 178 14) (List.append (slice program 192 14) (List.append (slice program 206 14) (List.append (slice program 220 14) (List.append (slice program 234 14) (List.append (slice program 248 14) (List.append (slice program 262 14) (List.append (slice program 276 14) (List.append (slice program 290 14) (List.append (slice program 304 14) (List.append (slice program 318 14) (List.append (slice program 332 14) (List.append (slice program 346 14) (List.append (slice program 360 14) (List.append (slice program 374 14) (List.append (slice program 388 14) (List.append (slice program 402 14) (slice program 416 7)))))))))))))))))))))))) = slice program 80 343 := by
  have part0 : List.append (slice program 402 14) (slice program 416 7) =
      slice program 402 21 := adjacent program 402 14 7
  have part1 : List.append (slice program 388 14) (slice program 402 21) =
      slice program 388 35 := adjacent program 388 14 21
  have part2 : List.append (slice program 374 14) (slice program 388 35) =
      slice program 374 49 := adjacent program 374 14 35
  have part3 : List.append (slice program 360 14) (slice program 374 49) =
      slice program 360 63 := adjacent program 360 14 49
  have part4 : List.append (slice program 346 14) (slice program 360 63) =
      slice program 346 77 := adjacent program 346 14 63
  have part5 : List.append (slice program 332 14) (slice program 346 77) =
      slice program 332 91 := adjacent program 332 14 77
  have part6 : List.append (slice program 318 14) (slice program 332 91) =
      slice program 318 105 := adjacent program 318 14 91
  have part7 : List.append (slice program 304 14) (slice program 318 105) =
      slice program 304 119 := adjacent program 304 14 105
  have part8 : List.append (slice program 290 14) (slice program 304 119) =
      slice program 290 133 := adjacent program 290 14 119
  have part9 : List.append (slice program 276 14) (slice program 290 133) =
      slice program 276 147 := adjacent program 276 14 133
  have part10 : List.append (slice program 262 14) (slice program 276 147) =
      slice program 262 161 := adjacent program 262 14 147
  have part11 : List.append (slice program 248 14) (slice program 262 161) =
      slice program 248 175 := adjacent program 248 14 161
  have part12 : List.append (slice program 234 14) (slice program 248 175) =
      slice program 234 189 := adjacent program 234 14 175
  have part13 : List.append (slice program 220 14) (slice program 234 189) =
      slice program 220 203 := adjacent program 220 14 189
  have part14 : List.append (slice program 206 14) (slice program 220 203) =
      slice program 206 217 := adjacent program 206 14 203
  have part15 : List.append (slice program 192 14) (slice program 206 217) =
      slice program 192 231 := adjacent program 192 14 217
  have part16 : List.append (slice program 178 14) (slice program 192 231) =
      slice program 178 245 := adjacent program 178 14 231
  have part17 : List.append (slice program 164 14) (slice program 178 245) =
      slice program 164 259 := adjacent program 164 14 245
  have part18 : List.append (slice program 150 14) (slice program 164 259) =
      slice program 150 273 := adjacent program 150 14 259
  have part19 : List.append (slice program 136 14) (slice program 150 273) =
      slice program 136 287 := adjacent program 136 14 273
  have part20 : List.append (slice program 122 14) (slice program 136 287) =
      slice program 122 301 := adjacent program 122 14 287
  have part21 : List.append (slice program 108 14) (slice program 122 301) =
      slice program 108 315 := adjacent program 108 14 301
  have part22 : List.append (slice program 94 14) (slice program 108 315) =
      slice program 94 329 := adjacent program 94 14 315
  have part23 : List.append (slice program 80 14) (slice program 94 329) =
      slice program 80 343 := adjacent program 80 14 329
  rw [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23]

theorem binding : ProgramCorrespondence names (slice donor 80 343) (slice body 80 343) :=
    partition donor ▸ partition body ▸ join (binds0) (join (binds1) (join (binds2) (join (binds3) (join (binds4) (join (binds5) (join (binds6) (join (binds7) (join (binds8) (join (binds9) (join (binds10) (join (binds11) (join (binds12) (join (binds13) (join (binds14) (join (binds15) (join (binds16) (join (binds17) (join (binds18) (join (binds19) (join (binds20) (join (binds21) (join (binds22) (join (binds23) (binds24))))))))))))))))))))))))

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 80 343) :=
    partition donor ▸ append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (append (bounds8 M) (append (bounds9 M) (append (bounds10 M) (append (bounds11 M) (append (bounds12 M) (append (bounds13 M) (append (bounds14 M) (append (bounds15 M) (append (bounds16 M) (append (bounds17 M) (append (bounds18 M) (append (bounds19 M) (append (bounds20 M) (append (bounds21 M) (append (bounds22 M) (append (bounds23 M) (bounds24 M))))))))))))))))))))))))

attribute [local irreducible] relabel in
theorem transport (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 80 343) (relabel names.symm s) t) :
    Trace M limits (slice body 80 343) s (relabel names t) := by
  exact binding.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean transport

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.ReferenceSparseForwardSource
