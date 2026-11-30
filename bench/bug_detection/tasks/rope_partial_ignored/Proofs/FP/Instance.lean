import bench.bug_detection.tasks.rope__sq16.Proofs.FP.WitnessWords
import bench.bug_detection.tasks.rope_partial_ignored.IO
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Bench.BugDetection.rope_partial_ignored
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RotaryPair
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 13000
set_option maxHeartbeats 12000000

namespace SourceProof

theorem original_instance : Kernels.original = source .partialWidth 256 16 := by rfl
theorem candidate_instance : Kernels.candidate = source .reference 256 16 := by rfl

def vals : (IO.FP.io Carrier).Inputs := by
  refine Fin.cases ?_ (fun i => Fin.elim0 i)
  exact fun idx => Carrier.bf (partnerData idx.1.val)

def bounds (region : RegionName) : Nat := if region ∈ (IO.FP.io Carrier).buffers then 32768 else 0

theorem q_bound : bounds "q" = 32768 := by simp [bounds, IO.FP.io, IO.core]
theorem out_bound : bounds "out" = 32768 := by simp [bounds, IO.FP.io, IO.core]

theorem in_bounds : (IO.FP.io Carrier).InBounds bounds vals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro region outside
    simp only [bounds, if_neg outside]
  · intro i idx _
    fin_cases i
    change TileIndex [32768] at idx
    change TileShape.linearIndex [32768] idx < bounds "q"
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,q_bound] using idx.1.isLt
  · intro o idx _
    fin_cases o
    change TileIndex [32768] at idx
    change TileShape.linearIndex [32768] idx < bounds "out"
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,out_bound] using idx.1.isLt
  · intro i
    fin_cases i

theorem input_cells : (IO.FP.io Carrier).InputCells vals (sample partnerData) := by
  intro i idx _
  fin_cases i
  change Cell.mk .bf16 (Carrier.bf (partnerData (TileShape.linearIndex [32768] idx))) =
      Cell.mk .bf16 (Carrier.bf (partnerData idx.1.val))
  simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]

theorem source_safe (rest : Algebra Carrier) (v : Variant) :
    ScheduleSafe bounds [{kernel:=source v 256 16,backend:=model rest,pids:=fun _=>0}] (sample partnerData) := by
  rw [scheduleSafe_singleton]
  exact safe (model rest) v 256 16 bounds (by rw [q_bound])
    (by rw [out_bound]) (sample partnerData)

theorem runs (rest : Algebra Carrier) :
    ∃ left right,
      runSchedule [{kernel := Kernels.original,backend := model rest,pids := fun _=>0}] (sample partnerData) = some left ∧
      runSchedule [{kernel := Kernels.candidate,backend := model rest,pids := fun _=>0}] (sample partnerData) = some right ∧
      left.mem "out" 192 = Cell.mk .bf16 (.bf (FP.Value.ofBits .bf16 0x3f80)) ∧
      right.mem "out" 192 = Cell.mk .bf16 (.bf (FP.Value.ofBits .bf16 0x3f0a)) := by
  let row : Fin 256 := ⟨1,by decide⟩
  let col : Fin 128 := ⟨64,by decide⟩
  have address : row.val*128+col.val=192 := rfl
  have leftWord : scalarResult (model rest) .partialWidth 16 (sample partnerData) row.val col.val =
      Carrier.bf (FP.Value.ofBits .bf16 0x3f80) := by
    change scalarResult (model rest) .partialWidth 16 (sample partnerData) 1 64 = _
    exact partial_passes_through rest 16
  have rightWord : scalarResult (model rest) .reference 16 (sample partnerData) row.val col.val =
      Carrier.bf (FP.Value.ofBits .bf16 0x3f0a) := by
    change scalarResult (model rest) .reference 16 (sample partnerData) 1 64 = _
    exact full_rotation rest 16 (by decide)
  obtain ⟨left,leftRun,leftCell⟩ := execution_witness (model rest) .partialWidth 256 16 (sample partnerData)
    row col 192 (FP.Value.ofBits .bf16 0x3f80) address leftWord
  obtain ⟨right,rightRun,rightCell⟩ := execution_witness (model rest) .reference 256 16 (sample partnerData)
    row col 192 (FP.Value.ofBits .bf16 0x3f0a) address rightWord
  refine ⟨left,right,?_,?_,leftCell,rightCell⟩
  · rw [original_instance,runSchedule_singleton]
    exact leftRun
  · rw [candidate_instance,runSchedule_singleton]
    exact rightRun

theorem distinct : (Cell.mk .bf16 (.bf (FP.Value.ofBits .bf16 0x3f80)) : Cell Carrier) ≠
    Cell.mk .bf16 (.bf (FP.Value.ofBits .bf16 0x3f0a)) := by
  intro equal
  have bits := congrArg (fun c : Cell Carrier => (toBF (c.read .bf16)).bits.toNat) equal
  change 0x3f80 = 0x3f0a at bits
  omega

end SourceProof

#axiomsClean SourceProof.original_instance
#axiomsClean SourceProof.candidate_instance
#axiomsClean SourceProof.q_bound
#axiomsClean SourceProof.out_bound
#axiomsClean SourceProof.in_bounds
#axiomsClean SourceProof.input_cells
#axiomsClean SourceProof.source_safe
#axiomsClean SourceProof.runs
#axiomsClean SourceProof.distinct

end
end VeriTile.Bench.BugDetection.rope_partial_ignored
