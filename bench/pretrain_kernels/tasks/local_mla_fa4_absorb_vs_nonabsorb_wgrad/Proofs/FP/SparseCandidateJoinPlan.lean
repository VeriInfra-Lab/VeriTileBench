import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateValueCast
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.IndexedSelection
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateJoinPlan

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf)
open local_mla_fa4_hd256_absorb_sink_wgrad.IndexedSelection (Index Plan)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

inductive Stage
  | key | value

def offset : Stage → Nat
  | .key => 644
  | .value => 649

def size : Stage → Nat
  | .key => 393216
  | .value => 262144

def output : Stage → RegionName
  | .key => "candidate_vcat_8"
  | .value => "candidate_vcat_9"

private def row (stride : Nat) := Index.map .lane (.remainder (.quotient .lane stride) 256)
private def head (width : Nat) := Index.map .lane (.remainder (.quotient .lane width) 8)
private def lane (width : Nat) := Index.map .lane (.remainder .lane width)
private def scaled (a : Index) (stride : Nat) := a.map (.times .lane stride)
private def reduced (a : Index) (modulus : Nat) := a.map (.remainder .lane modulus)

private def gradientIndex (width stride base : Nat) : Index :=
  ((scaled (reduced ((row stride).sub base) 128) stride).add (scaled (head width) width)).add (lane width)

def plan : Stage → Plan
  | .key => ⟨"r126_z", "r126_value", row 1536, 128, ⟨"candidate_vto_copy_43"⟩, gradientIndex 192 1536 0,
      ⟨"candidate_vto_copy_51"⟩, gradientIndex 192 1536 128⟩
  | .value => ⟨"r127_z", "r127_value", row 1024, 128, ⟨"candidate_vto_copy_44"⟩, gradientIndex 128 1024 0,
      ⟨"candidate_vto_copy_52"⟩, gradientIndex 128 1024 128⟩

def inputSize : Stage → Nat
  | .key => 196608
  | .value => 131072

abbrev leftSize := inputSize
abbrev rightSize := inputSize

private theorem narrowHead (base i : Nat) : (gradientIndex 192 1536 base).offset i < 196608 := by
  have fit (a b c : Nat) : a % 128 * 1536 + b % 8 * 192 + c % 192 < 196608 := by omega
  exact fit (i / 1536 % 256 - base) (i / 192) i

private theorem narrowValue (base i : Nat) : (gradientIndex 128 1024 base).offset i < 131072 := by
  have fit (a b c : Nat) : a % 128 * 1024 + b % 8 * 128 + c % 128 < 131072 := by omega
  exact fit (i / 1024 % 256 - base) (i / 128) i

theorem left_fit (stage : Stage) (i : Nat) : ((plan stage).leftIndex).offset i < leftSize stage := by
  cases stage
  · exact narrowHead 0 i
  · exact narrowValue 0 i

theorem right_fit (stage : Stage) (i : Nat) : ((plan stage).rightIndex).offset i < rightSize stage := by
  cases stage
  · exact narrowHead 128 i
  · exact narrowValue 128 i

def leftWord : Stage → Nat → FP.Value .bf16
  | .key => fun _ => plus16
  | .value => SparseCandidateValueCast.narrowed

def joinedWord (stage : Stage) (i : Nat) : FP.Value .bf16 :=
  if (plan stage).test.offset i < (plan stage).threshold then
    leftWord stage ((plan stage).leftIndex.offset i)
  else plus16

theorem packed (stage : Stage) (rows : Nat) (s : State Word) (i : TileIndex [rows])
    (left : MemoryAs s (Region.cast (plan stage).leftSource) (leftSize stage) (fun i => bf (leftWord stage i)))
    (right : MemoryAs s (Region.cast (plan stage).rightSource) (rightSize stage) (fun _ => bf plus16)) :
    (plan stage).words rows s i = store16 (joinedWord stage i.1.val) := by
  unfold Plan.words joinedWord
  split
  · rw [left _ (left_fit stage i.1.val), read_bf]
  · rw [right _ (right_fit stage i.1.val), read_bf]

theorem zero_key (i : Nat) : joinedWord .key i = plus16 := by
  unfold joinedWord leftWord
  split <;> rfl

#axiomsClean packed
#axiomsClean zero_key
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateJoinPlan
