import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.IndexedSelection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientJoinPlans

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf)
open IndexedSelection (Index Plan)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

inductive Stage
  | key | value | pack

def offset : Stage → Nat
  | .key => 674
  | .value => 679
  | .pack => 692

def size : Stage → Nat
  | .key | .value => 524288
  | .pack => 1835008

def output : Stage → RegionName
  | .key => "candidate_vcat_12"
  | .value => "candidate_vcat_13"
  | .pack => "candidate_vcat_14"

private def row := Index.map .lane (.remainder (.quotient .lane 2048) 256)
private def head := Index.map .lane (.remainder (.quotient .lane 256) 8)
private def lane := Index.map .lane (.remainder .lane 256)
private def scaled (a : Index) (stride : Nat) := a.map (.times .lane stride)
private def reduced (a : Index) (modulus : Nat) := a.map (.remainder .lane modulus)

private def gradientIndex (base : Nat) : Index :=
  ((scaled (reduced (row.sub base) 128) 2048).add (scaled head 256)).add lane

private def headCol := Index.map .lane (.remainder (.quotient .lane 512) 448)
private def page := Index.map .lane (.remainder (.quotient .lane 229376) 8)
private def col := Index.map .lane (.remainder .lane 512)

private def packedIndex (width base : Nat) : Index :=
  let c := headCol.sub base
  let flat := ((scaled page (width * 512)).add (scaled c 512)).add col
  let group := flat.map (.times (.remainder (.quotient .lane (width * 512)) 8) (width * 512))
  let row := scaled (reduced ((scaled page width).add c) width) 512
  (group.add row).add col

def plan : Stage → Plan
  | .key => ⟨"r132_z", "r132_value", row, 128, ⟨"candidate_vto_copy_49"⟩, gradientIndex 0,
      ⟨"candidate_vto_copy_58"⟩, gradientIndex 128⟩
  | .value => ⟨"r133_z", "r133_value", row, 128, ⟨"candidate_vto_copy_50"⟩, gradientIndex 0,
      ⟨"candidate_vto_copy_59"⟩, gradientIndex 128⟩
  | .pack => ⟨"r136_z", "r136_value", headCol, 192, ⟨"candidate_vbmm_22"⟩, packedIndex 192 0,
      ⟨"candidate_vbmm_23"⟩, packedIndex 256 192⟩

def leftSize : Stage → Nat
  | .key | .value => 262144
  | .pack => 786432

def rightSize : Stage → Nat
  | .key | .value => 262144
  | .pack => 1048576

private theorem gradient_bound (base i : Nat) : (gradientIndex base).offset i < 262144 := by
  have fit (a b c : Nat) : a % 128 * 2048 + b % 8 * 256 + c % 256 < 262144 := by omega
  exact fit (i / 2048 % 256 - base) (i / 256) i

private theorem packed_bound_left (i : Nat) : (packedIndex 192 0).offset i < 786432 := by
  let group := i / 229376 % 8
  let row := i / 512 % 448 - 0
  have fit (a b c : Nat) : a % 8 * 98304 + b % 192 * 512 + c % 512 < 786432 := by omega
  exact fit ((group * 98304 + row * 512 + i % 512) / 98304) (group * 192 + row) i

private theorem packed_bound_right (i : Nat) : (packedIndex 256 192).offset i < 1048576 := by
  let group := i / 229376 % 8
  let row := i / 512 % 448 - 192
  have fit (a b c : Nat) : a % 8 * 131072 + b % 256 * 512 + c % 512 < 1048576 := by omega
  exact fit ((group * 131072 + row * 512 + i % 512) / 131072) (group * 256 + row) i

theorem left_fit (stage : Stage) (i : Nat) : ((plan stage).leftIndex).offset i < leftSize stage := by
  cases stage
  · exact gradient_bound 0 i
  · exact gradient_bound 0 i
  · exact packed_bound_left i

theorem right_fit (stage : Stage) (i : Nat) : ((plan stage).rightIndex).offset i < rightSize stage := by
  cases stage
  · exact gradient_bound 128 i
  · exact gradient_bound 128 i
  · exact packed_bound_right i

theorem source (stage : Stage) :
    [(plan stage).instruction (size stage)] = (Kernels.candidate.surfaceBody.drop (offset stage + 1)).take 1 := by
  cases stage <;> rfl

theorem zero_word (stage : Stage) (rows : Nat) (s : State Word) (i : TileIndex [rows])
    (left : MemoryAs s (Region.cast (plan stage).leftSource) (leftSize stage) (fun _ => bf plus16))
    (right : MemoryAs s (Region.cast (plan stage).rightSource) (rightSize stage) (fun _ => bf plus16)) :
    (plan stage).words rows s i = store16 plus16 := by
  unfold Plan.words
  split
  · rw [left _ (left_fit stage i.1.val), read_bf]
  · rw [right _ (right_fit stage i.1.val), read_bf]

#axiomsClean source
#axiomsClean zero_word
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientJoinPlans
