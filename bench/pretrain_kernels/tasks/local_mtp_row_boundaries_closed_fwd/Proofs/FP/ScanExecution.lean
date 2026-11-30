import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.ScanLoop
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

attribute [local irreducible] cumsumStore

theorem cumsum_executes {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α)
    (s : State α) (flags : Lane→Bool) (b : RegionName→Nat)
    (source : ∀ i : Lane, (s.mem "candidate_vto_copy" i.val).read .int=(if flags i then 1 else 0))
    (read : 127≤b "candidate_vto_copy") (write : n≤b "candidate_vcumsum") :
    ∃ t, VeriTile.Triton.FP.StableTopKScratch.Trace M b (candidateCumsumWidth n).surfaceBody s t ∧
      Frames [("candidate_vcumsum",n)] s t ∧
      ∀ j : Fin n, t.mem "candidate_vcumsum" j.val=Cell.mk .int (Int.ofNat (scanPrefix flags ⟨j.val,j.isLt.trans_le fits⟩ 127)) := by
  let first := cumsumSetup n M s
  have initial : CumsumReady n fits flags 0 first.val := cumsum_setup_ready n fits M s flags source
  have next (cur : Nat) (z : State α) (inside : cur<127) (ready : CumsumReady n fits flags cur z) :
      ∃ t, run M (cumsumLoop n) (z.setReg "r2_lane" .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (cumsumLoop n) (z.setReg "r2_lane" .nat [] (fun _=>cur)) ∧
        CumsumReady n fits flags (cur+1) t ∧ t.mem=z.mem :=
    ⟨(cumsumStep n fits M z flags cur ready).val,(cumsumStep n fits M z flags cur ready).property,
      cumsum_step_safe n fits M z flags cur inside ready b read,
      cumsum_step_ready n fits M z flags cur inside ready,rfl⟩
  obtain ⟨u,ran,safe,ready,mem⟩ := run_range M b "r2_lane" (cumsumLoop n) 127
    (fun cur z=>CumsumReady n fits flags cur z) next 0 (by decide) first.val initial
  let final := cumsumStore n fits M u flags ready
  have head : VeriTile.Triton.FP.StableTopKScratch.Trace M b (cumsumHead n) s first.val := ⟨first.property,cumsum_setup_safe n M s b⟩
  have tail : VeriTile.Triton.FP.StableTopKScratch.Trace M b (cumsumTail n) u final.val := ⟨final.property,cumsum_store_safe n fits M u flags ready b write⟩
  refine ⟨final.val,?_,?_,cumsum_store_cell n fits M u flags ready⟩
  · rw [cumsum_split]
    exact (head.concat (VeriTile.Triton.FP.StableTopKScratch.Trace.rangeStmt ran safe)).concat tail
  · intro reg i outside
    have beginMem : first.val.mem=s.mem := rfl
    have last := cumsum_store_frame n fits M u flags ready reg i (outside ("candidate_vcumsum",n) (by simp))
    exact last.trans (congrFun (congrFun (mem.trans beginMem) reg) i)

#axiomsClean cumsum_executes

end
end VeriTile.Triton.FP.MTPBoundary
