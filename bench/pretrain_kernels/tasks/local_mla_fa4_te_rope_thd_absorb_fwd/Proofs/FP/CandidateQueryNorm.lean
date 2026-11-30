import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.QueryNormWiden
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.QueryNormSquare
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.QueryNormMean
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.QueryNormEpsilon
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.QueryNormInverseRoot
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.QueryNormNormalize
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.QueryNormGain
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.QueryNormNarrow
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateQueryNorm

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp model sixteen16 sixteen32 one16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude
  (keep write_frame)
open TraceSources (pin)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 19000000

private abbrev limits := BufferBounds.bounds

def writtenTail : List (RegionName × Nat) :=
  [("candidate_vpow_3", 32768), ("candidate_vmean", 128), ("candidate_vadd_3", 128),
   ("candidate_vrsqrt", 128), ("candidate_vmul_13", 32768), ("candidate_vmul_14", 32768), ("candidate_vto_copy_21", 32768)]

def written : List (RegionName × Nat) := ("candidate_vto_copy_20", 32768) :: writtenTail

def normalizationTail : List ComputeStmt :=
  (QueryNormSquare.code 32768).surfaceBody ++
  (QueryNormMean.code 128).surfaceBody ++
  (QueryNormEpsilon.code 128).surfaceBody ++
  (QueryNormInverseRoot.code 128).surfaceBody ++
  (QueryNormNormalize.code 32768).surfaceBody ++
  (QueryNormGain.code 32768).surfaceBody ++ (QueryNormNarrow.code 32768).surfaceBody

private theorem source (shifted : Bool) :
    (QueryNormWiden.code 32768).surfaceBody ++ normalizationTail =
      ((SourceLayout.candidateBody shifted).drop 88).take 41 := by
  cases shifted <;> rfl

attribute [local irreducible]
  QueryNormSquare.evaluate QueryNormMean.evaluate QueryNormEpsilon.evaluate
  QueryNormInverseRoot.evaluate QueryNormNormalize.evaluate QueryNormGain.evaluate QueryNormNarrow.evaluate in
theorem execute_tail (M : Algebra Word) (s0 : State Word)
    (widened : MemoryAs s0 "candidate_vto_copy_20" 32768 (fun _ => fp sixteen32))
    (gain : MemoryAs s0 "candidate_vto_copy_1" 256 (fun _ => bf one16)) :
    ∃ t, Trace (model M) limits normalizationTail s0 t ∧
      MemoryAs t "candidate_vto_copy_21" 32768 (fun _ => bf one16) ∧
      Frames writtenTail s0 t := by
  let p1 := QueryNormSquare.evaluate M 32768 s0
  let s1 := p1.val
  have run1 : Trace (model M) limits (QueryNormSquare.code 32768).surfaceBody s0 s1 :=
    ⟨p1.property, QueryNormSquare.safe M 32768 s0 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have frame1 : Frames [("candidate_vpow_3", 32768)] s0 s1 :=
    write_frame (QueryNormSquare.frame M 32768 s0)
  have w1 := QueryNormSquare.readback M 32768 s0 (by decide) widened
  let p2 := QueryNormMean.evaluate M 128 s1
  let s2 := p2.val
  have run2 : Trace (model M) limits (QueryNormMean.code 128).surfaceBody s1 s2 :=
    ⟨p2.property, QueryNormMean.safe M 128 s1 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have frame2 : Frames [("candidate_vmean", 128)] s1 s2 :=
    write_frame (QueryNormMean.frame M 128 s1)
  have w2 := QueryNormMean.readback M 128 s1 (by decide) w1
  let p3 := QueryNormEpsilon.evaluate M 128 s2
  let s3 := p3.val
  have run3 : Trace (model M) limits (QueryNormEpsilon.code 128).surfaceBody s2 s3 :=
    ⟨p3.property, QueryNormEpsilon.safe M 128 s2 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have frame3 : Frames [("candidate_vadd_3", 128)] s2 s3 :=
    write_frame (QueryNormEpsilon.frame M 128 s2)
  have w3 := QueryNormEpsilon.readback M 128 s2 (by decide) w2
  let p4 := QueryNormInverseRoot.evaluate M 128 s3
  let s4 := p4.val
  have run4 : Trace (model M) limits (QueryNormInverseRoot.code 128).surfaceBody s3 s4 :=
    ⟨p4.property, QueryNormInverseRoot.safe M 128 s3 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have frame4 : Frames [("candidate_vrsqrt", 128)] s3 s4 :=
    write_frame (QueryNormInverseRoot.frame M 128 s3)
  have w4 := QueryNormInverseRoot.readback M 128 s3 (by decide) w3
  let p5 := QueryNormNormalize.evaluate M 32768 s4
  let s5 := p5.val
  have run5 : Trace (model M) limits (QueryNormNormalize.code 32768).surfaceBody s4 s5 :=
    ⟨p5.property, QueryNormNormalize.safe M 32768 s4 limits (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  have frame5 : Frames [("candidate_vmul_13", 32768)] s4 s5 :=
    write_frame (QueryNormNormalize.frame M 32768 s4)
  have unchangedWidened := frame1.append (frame2.append (frame3.append frame4))
  have preservedWidened := keep unchangedWidened (by decide) widened
  have w5 := QueryNormNormalize.readback M 32768 s4 (by decide) preservedWidened w4
  let p6 := QueryNormGain.evaluate M 32768 s5
  let s6 := p6.val
  have run6 : Trace (model M) limits (QueryNormGain.code 32768).surfaceBody s5 s6 :=
    ⟨p6.property, QueryNormGain.safe M 32768 s5 limits (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  have frame6 : Frames [("candidate_vmul_14", 32768)] s5 s6 :=
    write_frame (QueryNormGain.frame M 32768 s5)
  have throughNormalize := frame1.append (frame2.append (frame3.append (frame4.append frame5)))
  have preservedGain := keep throughNormalize (by decide) gain
  have w6 := QueryNormGain.readback M 32768 s5 (by decide) preservedGain w5
  let p7 := QueryNormNarrow.evaluate M 32768 s6
  let s7 := p7.val
  have run7 : Trace (model M) limits (QueryNormNarrow.code 32768).surfaceBody s6 s7 :=
    ⟨p7.property, QueryNormNarrow.safe M 32768 s6 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have frame7 : Frames [("candidate_vto_copy_21", 32768)] s6 s7 :=
    write_frame (QueryNormNarrow.frame M 32768 s6)
  have w7 := QueryNormNarrow.readback M 32768 s6 (by decide) w6
  have runAll : Trace (model M) limits normalizationTail s0 s7 :=
    (((((run1.concat run2).concat run3).concat run4).concat run5).concat run6).concat run7
  have frameAll : Frames writtenTail s0 s7 :=
    frame1.append (frame2.append (frame3.append (frame4.append (frame5.append (frame6.append frame7)))))
  exact ⟨s7, runAll, w7, frameAll⟩

attribute [local irreducible] QueryNormWiden.evaluate in
theorem execute (M : Algebra Word) (shifted : Bool) (s : State Word)
    (seed : MemoryAs s "candidate_vmm" 32768 (fun _ => bf sixteen16))
    (gain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidateBody shifted).drop 88 |>.take 41) s t ∧
      MemoryAs t "candidate_vto_copy_21" 32768 (fun _ => bf one16) ∧
      Frames written s t := by
  let initial := QueryNormWiden.evaluate M 32768 s
  have first : Trace (model M) limits (QueryNormWiden.code 32768).surfaceBody s initial.val :=
    ⟨initial.property, QueryNormWiden.safe M 32768 s limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have frame : Frames [("candidate_vto_copy_20", 32768)] s initial.val :=
    write_frame (QueryNormWiden.frame M 32768 s)
  have widened := QueryNormWiden.readback M 32768 s (by decide) seed
  obtain ⟨t, last, data, preserved⟩ := execute_tail M initial.val widened
    (keep frame (by decide) gain)
  exact ⟨t, pin (first.concat last) (source shifted), data, frame.append preserved⟩

#axiomsClean source
#axiomsClean execute_tail
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateQueryNorm
