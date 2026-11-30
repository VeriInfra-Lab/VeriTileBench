import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.FirstLoop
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

attribute [local irreducible] firstSumStore

theorem firstSum_executes {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α)
    (s : State α) (flags : Lane→Bool) (b : RegionName→Nat)
    (source : ∀ i : Lane, (s.mem "candidate_vwhere" i.val).read .int=Int.ofNat (selectPosition flags i 1))
    (read : 127≤b "candidate_vwhere") (write : n≤b "candidate_vsum_1") :
    ∃ t, VeriTile.Triton.FP.StableTopKScratch.Trace M b (candidateFirstSumWidth n).surfaceBody s t ∧
      Frames [("candidate_vsum_1",n)] s t ∧
      ∀ j : Fin n, t.mem "candidate_vsum_1" j.val=Cell.mk .int (Int.ofNat (positionPrefix flags 1 127)) := by
  let first := firstSumSetup n M s
  have initial : FirstSumReady n fits flags 0 first.val := firstSum_setup_ready n fits M s flags source
  have next (cur : Nat) (z : State α) (inside : cur<127) (ready : FirstSumReady n fits flags cur z) :
      ∃ t, run M (firstSumLoop n) (z.setReg "r6_lane" .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (firstSumLoop n) (z.setReg "r6_lane" .nat [] (fun _=>cur)) ∧
        FirstSumReady n fits flags (cur+1) t ∧ t.mem=z.mem :=
    ⟨(firstSumStep n fits M z flags cur ready).val,(firstSumStep n fits M z flags cur ready).property,
      firstSum_step_safe n fits M z flags cur inside ready b read,
      firstSum_step_ready n fits M z flags cur inside ready,rfl⟩
  obtain ⟨u,ran,safe,ready,mem⟩ := run_range M b "r6_lane" (firstSumLoop n) 127
    (fun cur z=>FirstSumReady n fits flags cur z) next 0 (by decide) first.val initial
  let final := firstSumStore n fits M u flags ready
  have head : VeriTile.Triton.FP.StableTopKScratch.Trace M b (firstSumHead n) s first.val := ⟨first.property,firstSum_setup_safe n M s b⟩
  have tail : VeriTile.Triton.FP.StableTopKScratch.Trace M b (firstSumTail n) u final.val := ⟨final.property,firstSum_store_safe n fits M u flags ready b write⟩
  refine ⟨final.val,?_,?_,firstSum_store_cell n fits M u flags ready⟩
  · rw [firstSum_split]
    exact (head.concat (VeriTile.Triton.FP.StableTopKScratch.Trace.rangeStmt ran safe)).concat tail
  · intro reg i outside
    have beginMem : first.val.mem=s.mem := rfl
    have last := firstSum_store_frame n fits M u flags ready reg i (outside ("candidate_vsum_1",n) (by simp))
    exact last.trans (congrFun (congrFun (mem.trans beginMem) reg) i)

#axiomsClean firstSum_executes

end
end VeriTile.Triton.FP.MTPBoundary
