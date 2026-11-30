import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateInputCopy
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateScalar01
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateScalar02
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateScalar03
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateScalar04
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateScalar05
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateScalar06
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateScalar07
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateScalar08
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidatePrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window)
open VeriTile.Triton.FP.MLARotary (WriteStep)
open VeriTile.Bench.PretrainKernels

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000

def code (cols : Nat) : List ComputeStmt :=
  [(CandidateInputCopy.code 107712 cols).surfaceBody,
   (CandidateScalar01.code 107712).surfaceBody,
   (CandidateScalar02.code 107712 cols).surfaceBody,
   (CandidateScalar03.code 107712 cols).surfaceBody,
   (CandidateScalar04.code 107712).surfaceBody,
   (CandidateScalar05.code 107712 cols).surfaceBody,
   (CandidateScalar06.code 107712 cols).surfaceBody,
   (CandidateScalar07.code 107712 cols).surfaceBody,
   (CandidateScalar08.code 107712 cols).surfaceBody].flatten

def writes : List Window :=
  [("candidate_vto_copy",107712),
   ("candidate_vto_copy_1",107712),
   ("candidate_vsub",107712),
   ("candidate_vfma",107712),
   ("candidate_vsub_1",107712),
   ("candidate_vneg",107712),
   ("candidate_vsub_2",107712),
   ("candidate_vfma_1",107712),
   ("candidate_vto_copy_3",107712)]

def requiredPorts : List RegionName := "input0" :: writes.map Prod.fst

theorem narrow_source : code 136 =
    (local_muon_fused_vs_loop.StageSources.candidateStages.take 9).flatten := by
  simp only [code,CandidateInputCopy.narrow_source,
    CandidateScalar01.narrow_source,
    CandidateScalar02.narrow_source,
    CandidateScalar03.narrow_source,
    CandidateScalar04.narrow_source,
    CandidateScalar05.narrow_source,
    CandidateScalar06.narrow_source,
    CandidateScalar07.narrow_source,
    CandidateScalar08.narrow_source]
  all_goals rfl

theorem wide_source : code 264 =
    (local_muon_fused_vs_loop_wide.StageSources.candidateStages.take 9).flatten := by
  simp only [code,CandidateInputCopy.wide_source,
    CandidateScalar01.wide_source,
    CandidateScalar02.wide_source,
    CandidateScalar03.wide_source,
    CandidateScalar04.wide_source,
    CandidateScalar05.wide_source,
    CandidateScalar06.wide_source,
    CandidateScalar07.wide_source,
    CandidateScalar08.wide_source]
  all_goals rfl

theorem captureWrite {M : Algebra Word} {b : RegionName → Nat}
    {program : List ComputeStmt} {s : State Word} {r : RegionName} {n : Nat}
    (word : Cell Word) (finished : {t : State Word // run M program s = some t})
    (safe : Safety.traceSafeList M b program s)
    (frame : ∀ q i, q ≠ r ∨ n ≤ i → finished.val.mem q i = s.mem q i)
    (reads : ∀ i < n, finished.val.mem r i = word) :
    ∃ t, WriteStep M b program r n s t ∧ ∀ i < n, t.mem r i = word :=
  ⟨finished.val,⟨⟨finished.property,safe⟩,frame⟩,reads⟩

theorem stepFrame {M : Algebra Word} {b : RegionName → Nat}
    {program : List ComputeStmt} {s t : State Word} {r : RegionName} {n : Nat}
    (step : WriteStep M b program r n s t) : Frames [(r,n)] s t := by
  intro q i outside
  exact step.frame q i (outside (r,n) (by simp))

theorem carryRead {s t : State Word} {windows : List Window} {r : RegionName}
    {n : Nat} {word : Cell Word} (frame : Frames windows s t) (fresh : r ∉ windows.map Prod.fst)
    (read : ∀ i < n, s.mem r i = word) :
    ∀ i < n, t.mem r i = word := by
  intro i range
  have outside : ∀ w ∈ windows, r ≠ w.1 ∨ w.2 ≤ i := by
    intro w member
    left
    intro eq
    apply fresh
    rw [eq]
    exact List.mem_map_of_mem member
  exact (frame r i outside).trans (read i range)

attribute [local irreducible] CandidateInputCopy.execute
  CandidateScalar01.execute CandidateScalar02.execute CandidateScalar03.execute CandidateScalar04.execute
  CandidateScalar05.execute CandidateScalar06.execute CandidateScalar07.execute CandidateScalar08.execute in
theorem run_prefix (rest : Algebra Word) (b : RegionName → Nat) (cols : Nat)
    (layout : cols = 136 ∨ cols = 264) (s : State Word)
    (fits : ∀ r ∈ requiredPorts, 107712 ≤ b r)
    (input : ∀ i < 107712, s.mem "input0" i = Cell.mk .bf16 (store16 gradient)) :
    ∃ t, Trace (model rest) b (code cols) s t ∧
      (∀ i < 107712, t.mem "candidate_vto_copy_3" i = Cell.mk .bf16 (store16 candidateMomentum)) ∧
      Frames writes s t := by
  let wideGradient := store32 (to32 gradient)
  let wideZero := store32 zero32
  let afterSubtract := store32 (FP.sub .ieeeValue (to32 gradient) zero32)
  let firstMomentum := store32 candidateFirst
  let complementWord := store32 complement
  let negativeComplement := store32 complement.neg
  let momentumDelta := store32 (FP.sub .ieeeValue candidateFirst (to32 gradient))
  let secondMomentum := store32 (FP.fma .ieeeValue complement.neg (FP.sub .ieeeValue candidateFirst (to32 gradient)) candidateFirst)
  let narrowMomentum := store16 candidateMomentum
  obtain ⟨s0,step0,read0⟩ := captureWrite
    (Cell.mk .real wideGradient)
    (CandidateInputCopy.execute rest 107712 cols s)
    (CandidateInputCopy.safe rest 107712 cols layout s b (fits "input0" (by decide)) (fits "candidate_vto_copy" (by decide)))
    (CandidateInputCopy.frame rest 107712 cols s)
    (CandidateInputCopy.words rest 107712 cols layout s gradient input)
  obtain ⟨s1,step1,read1⟩ := captureWrite
    (Cell.mk .real wideZero)
    (CandidateScalar01.execute rest 107712 s0)
    (CandidateScalar01.safe rest 107712 s0 b (fits "candidate_vto_copy_1" (by decide)))
    (CandidateScalar01.frame rest 107712 s0)
    (CandidateScalar01.words rest 107712 s0)
  have carried2_0 := carryRead (r := "candidate_vto_copy") (stepFrame step1) (by decide) read0
  obtain ⟨s2,step2,read2⟩ := captureWrite
    (Cell.mk .real afterSubtract)
    (CandidateScalar02.execute rest 107712 cols s1)
    (CandidateScalar02.safe rest 107712 cols layout s1 b (fits "candidate_vto_copy" (by decide)) (fits "candidate_vto_copy_1" (by decide)) (fits "candidate_vsub" (by decide)))
    (CandidateScalar02.frame rest 107712 cols s1)
    (CandidateScalar02.words rest 107712 cols layout s1 wideGradient wideZero carried2_0 read1)
  have carried3_1 := carryRead (r := "candidate_vto_copy_1") (stepFrame step2) (by decide) read1
  obtain ⟨s3,step3,read3⟩ := captureWrite
    (Cell.mk .real firstMomentum)
    (CandidateScalar03.execute rest 107712 cols s2)
    (CandidateScalar03.safe rest 107712 cols layout s2 b (fits "candidate_vsub" (by decide)) (fits "candidate_vto_copy_1" (by decide)) (fits "candidate_vfma" (by decide)))
    (CandidateScalar03.frame rest 107712 cols s2)
    (CandidateScalar03.words rest 107712 cols layout s2 afterSubtract wideZero read2 carried3_1)
  obtain ⟨s4,step4,read4⟩ := captureWrite
    (Cell.mk .real complementWord)
    (CandidateScalar04.execute rest 107712 s3)
    (CandidateScalar04.safe rest 107712 s3 b (fits "candidate_vsub_1" (by decide)))
    (CandidateScalar04.frame rest 107712 s3)
    (CandidateScalar04.words rest 107712 s3)
  obtain ⟨s5,step5,read5⟩ := captureWrite
    (Cell.mk .real negativeComplement)
    (CandidateScalar05.execute rest 107712 cols s4)
    (CandidateScalar05.safe rest 107712 cols layout s4 b (fits "candidate_vsub_1" (by decide)) (fits "candidate_vneg" (by decide)))
    (CandidateScalar05.frame rest 107712 cols s4)
    (CandidateScalar05.words rest 107712 cols layout s4 complementWord read4)
  have frame45 := (stepFrame step4).append (stepFrame step5)
  have frame15 := (stepFrame step1).append ((stepFrame step2).append ((stepFrame step3).append frame45))
  have carried6_3 := carryRead (r := "candidate_vfma") frame45 (by decide) read3
  have carried6_0 := carryRead (r := "candidate_vto_copy") frame15 (by decide) read0
  obtain ⟨s6,step6,read6⟩ := captureWrite
    (Cell.mk .real momentumDelta)
    (CandidateScalar06.execute rest 107712 cols s5)
    (CandidateScalar06.safe rest 107712 cols layout s5 b (fits "candidate_vfma" (by decide)) (fits "candidate_vto_copy" (by decide)) (fits "candidate_vsub_2" (by decide)))
    (CandidateScalar06.frame rest 107712 cols s5)
    (CandidateScalar06.words rest 107712 cols layout s5 firstMomentum wideGradient carried6_3 carried6_0)
  have carried7_5 := carryRead (r := "candidate_vneg") (stepFrame step6) (by decide) read5
  have carried7_3 := carryRead (r := "candidate_vfma") (frame45.append (stepFrame step6)) (by decide) read3
  obtain ⟨s7,step7,read7⟩ := captureWrite
    (Cell.mk .real secondMomentum)
    (CandidateScalar07.execute rest 107712 cols s6)
    (CandidateScalar07.safe rest 107712 cols layout s6 b (fits "candidate_vneg" (by decide)) (fits "candidate_vsub_2" (by decide)) (fits "candidate_vfma" (by decide)) (fits "candidate_vfma_1" (by decide)))
    (CandidateScalar07.frame rest 107712 cols s6)
    (CandidateScalar07.words rest 107712 cols layout s6 negativeComplement momentumDelta firstMomentum carried7_5 read6 carried7_3)
  obtain ⟨s8,step8,read8⟩ := captureWrite
    (Cell.mk .bf16 narrowMomentum)
    (CandidateScalar08.execute rest 107712 cols s7)
    (CandidateScalar08.safe rest 107712 cols layout s7 b (fits "candidate_vfma_1" (by decide)) (fits "candidate_vto_copy_3" (by decide)))
    (CandidateScalar08.frame rest 107712 cols s7)
    (CandidateScalar08.words rest 107712 cols layout s7 secondMomentum read7)
  refine ⟨s8,?_,read8,?_⟩
  · simpa only [code,List.flatten_cons,List.flatten_nil,List.append_nil] using (step0.trace.concat (step1.trace.concat (step2.trace.concat (step3.trace.concat (step4.trace.concat (step5.trace.concat (step6.trace.concat (step7.trace.concat step8.trace))))))))
  · exact ((stepFrame step0).append ((stepFrame step1).append ((stepFrame step2).append ((stepFrame step3).append ((stepFrame step4).append ((stepFrame step5).append ((stepFrame step6).append ((stepFrame step7).append (stepFrame step8)))))))))

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean captureWrite
#axiomsClean stepFrame
#axiomsClean carryRead
#axiomsClean run_prefix

end
end VeriTile.Triton.FP.MuonFusedUniform.CandidatePrefix
