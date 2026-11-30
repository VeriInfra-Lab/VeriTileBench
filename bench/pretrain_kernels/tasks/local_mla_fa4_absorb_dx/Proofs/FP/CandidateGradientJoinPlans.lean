import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.IndexedSelection
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateGradientJoinPlans

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf)
open local_mla_fa4_hd256_absorb_sink_wgrad.IndexedSelection (Index Plan)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

inductive Stage
  | query | key | value

def offset : Stage → Nat
  | .query => 672
  | .key => 677
  | .value => 682

def size : Stage → Nat
  | .query | .key => 393216
  | .value => 262144

def output : Stage → RegionName
  | .query => "candidate_vcat_7"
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
  | .query => ⟨"r132_z", "r132_value", row 1536, 128, ⟨"candidate_vto_copy_41"⟩, gradientIndex 192 1536 0,
      ⟨"candidate_vto_copy_49"⟩, gradientIndex 192 1536 128⟩
  | .key => ⟨"r133_z", "r133_value", row 1536, 128, ⟨"candidate_vto_copy_42"⟩, gradientIndex 192 1536 0,
      ⟨"candidate_vto_copy_50"⟩, gradientIndex 192 1536 128⟩
  | .value => ⟨"r134_z", "r134_value", row 1024, 128, ⟨"candidate_vto_copy_43"⟩, gradientIndex 128 1024 0,
      ⟨"candidate_vto_copy_51"⟩, gradientIndex 128 1024 128⟩

def inputSize : Stage → Nat
  | .query | .key => 196608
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
  · exact narrowHead 0 i
  · exact narrowValue 0 i

theorem right_fit (stage : Stage) (i : Nat) : ((plan stage).rightIndex).offset i < rightSize stage := by
  cases stage
  · exact narrowHead 128 i
  · exact narrowHead 128 i
  · exact narrowValue 128 i

theorem zero_word (stage : Stage) (rows : Nat) (s : State Word) (i : TileIndex [rows])
    (left : MemoryAs s (Region.cast (plan stage).leftSource) (leftSize stage) (fun _ => bf plus16))
    (right : MemoryAs s (Region.cast (plan stage).rightSource) (rightSize stage) (fun _ => bf plus16)) :
    (plan stage).words rows s i = store16 plus16 := by
  unfold Plan.words
  split
  · rw [left _ (left_fit stage i.1.val), read_bf]
  · rw [right _ (right_fit stage i.1.val), read_bf]

#axiomsClean zero_word
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateGradientJoinPlans
