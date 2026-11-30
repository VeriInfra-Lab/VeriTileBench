import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.MatrixCandidate59
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 13000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem matrix_frame_candidate59 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate59 rows cols s) :
    MatrixFrame "candidate_vmm_3" s (workCandidate59 rest rows cols s axes).val := by
  intro r i other
  simp only [workCandidate59]
  refine (State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vmm_3"
    (fun j => j.1.val*512+j.2.1.val) _ _ r i (Or.inl other) _).trans ?_
  rfl

attribute [local irreducible] prepareCandidate59 workCandidate59 in
theorem execute_candidate59_at (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (rows cols : Nat) (rowsFit : rows≤8) (colsFit : cols≤512) (s : State Word) :
    ∃ t, Trace (model rest) b (widthCandidate59 rows cols).surfaceBody s t ∧
      MatrixFrame "candidate_vmm_3" s t := by
  let a := prepareCandidate59 rest rows cols s
  let ready := preparedCandidate59 rest rows cols s
  let t := workCandidate59 rest rows cols a.val ready
  have init : Trace (model rest) b (startCandidate59 rows cols) s a.val :=
    ⟨a.property,safePrepareCandidate59 rest rows cols s b⟩
  have work : Trace (model rest) b (bodyCandidate59 rows cols) a.val t.val :=
    ⟨t.property,safeWorkCandidate59 rest rows cols a.val ready b rowsFit colsFit
      (fit "candidate_vto_copy_19" 2048 (by decide)) (fit "input3" 524288 (by decide))
      (fit "candidate_vmm_3" 4096 (by decide))⟩
  have mem : a.val.mem=s.mem := by unfold a prepareCandidate59; rfl
  refine ⟨t.val,?_,?_⟩
  · rw [splitCandidate59]
    exact init.concat work
  · intro r i other
    exact (matrix_frame_candidate59 rest rows cols a.val ready r i other).trans (congrFun (congrFun mem r) i)

theorem execute_candidate59 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, Trace (model rest) b candidate59.surfaceBody s t ∧ MatrixFrame "candidate_vmm_3" s t := by
  simpa only [widthCandidate59_exact] using execute_candidate59_at rest b fit 8 512
    (by decide) (by decide) s

#axiomsClean matrix_frame_candidate59
#axiomsClean execute_candidate59_at
#axiomsClean execute_candidate59
end
end VeriTile.Triton.FP.FA4MLA.Decode
