import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.SecondLoop
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Triton.FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Frames)
noncomputable section
set_option maxRecDepth 17500
set_option maxHeartbeats 7200000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] TileShape.allIndices

attribute [local irreducible] secondSumStore

theorem secondSum_executes {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α)
    (s : State α) (flags : Lane→Bool) (b : RegionName→Nat)
    (source : ∀ i : Lane, (s.mem "candidate_vwhere_1" i.val).read .int=Int.ofNat (selectPosition flags i 2))
    (read : 127≤b "candidate_vwhere_1") (write : n≤b "candidate_vsum_2") :
    ∃ t, VeriTile.Triton.FP.StableTopKScratch.Trace M b (candidateSecondSumWidth n).surfaceBody s t ∧
      Frames [("candidate_vsum_2",n)] s t ∧
      ∀ j : Fin n, t.mem "candidate_vsum_2" j.val=Cell.mk .int (Int.ofNat (positionPrefix flags 2 127)) := by
  let first := secondSumSetup n M s
  have initial : SecondSumReady n fits flags 0 first.val := secondSum_setup_ready n fits M s flags source
  have next (cur : Nat) (z : State α) (inside : cur<127) (ready : SecondSumReady n fits flags cur z) :
      ∃ t, run M (secondSumLoop n) (z.setReg "r10_lane" .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (secondSumLoop n) (z.setReg "r10_lane" .nat [] (fun _=>cur)) ∧
        SecondSumReady n fits flags (cur+1) t ∧ t.mem=z.mem :=
    ⟨(secondSumStep n fits M z flags cur ready).val,(secondSumStep n fits M z flags cur ready).property,
      secondSum_step_safe n fits M z flags cur inside ready b read,
      secondSum_step_ready n fits M z flags cur inside ready,rfl⟩
  obtain ⟨u,ran,safe,ready,mem⟩ := run_range M b "r10_lane" (secondSumLoop n) 127
    (fun cur z=>SecondSumReady n fits flags cur z) next 0 (by decide) first.val initial
  let final := secondSumStore n fits M u flags ready
  have head : VeriTile.Triton.FP.StableTopKScratch.Trace M b (secondSumHead n) s first.val := ⟨first.property,secondSum_setup_safe n M s b⟩
  have tail : VeriTile.Triton.FP.StableTopKScratch.Trace M b (secondSumTail n) u final.val := ⟨final.property,secondSum_store_safe n fits M u flags ready b write⟩
  refine ⟨final.val,?_,?_,secondSum_store_cell n fits M u flags ready⟩
  · rw [secondSum_split]
    exact (head.concat (VeriTile.Triton.FP.StableTopKScratch.Trace.rangeStmt ran safe)).concat tail
  · intro reg i outside
    have beginMem : first.val.mem=s.mem := rfl
    have last := secondSum_store_frame n fits M u flags ready reg i (outside ("candidate_vsum_2",n) (by simp))
    exact last.trans (congrFun (congrFun (mem.trans beginMem) reg) i)

#axiomsClean secondSum_executes

end
end VeriTile.Triton.FP.MTPBoundary
