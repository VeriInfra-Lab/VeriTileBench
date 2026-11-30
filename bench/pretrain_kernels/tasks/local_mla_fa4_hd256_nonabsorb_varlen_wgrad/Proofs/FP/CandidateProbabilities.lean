import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ScoreNormalization.Narrow

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateProbabilities

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_absorb_varlen_dx
open CandidateScoreWiden (Segment width size Widened)
open CandidateWideScore (area)
open ScoreNormalization
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero)

noncomputable section
set_option maxRecDepth 35500
set_option maxHeartbeats 4200000

def pPort : Segment → RegionName
  | .first => "candidate_vsoftmax"
  | .middle => "candidate_vsoftmax_1"
  | .last => "candidate_vsoftmax_2"

def wPort : Segment → RegionName
  | .first => "candidate_vto_copy_25"
  | .middle => "candidate_vto_copy_28"
  | .last => "candidate_vto_copy_31"

def qPort : Segment → RegionName
  | .first => "candidate_vto_copy_23"
  | .middle => "candidate_vto_copy_26"
  | .last => "candidate_vto_copy_29"

def kPort : Segment → RegionName
  | .first => "candidate_vto_copy_24"
  | .middle => "candidate_vto_copy_27"
  | .last => "candidate_vto_copy_30"

def Wide (s : State Word) (seg : Segment) (query : Bool) : Prop :=
  ∀ i, i < 8 * width seg * 256 → ∃ v : FP.Value .fp32,
    s.mem (if query then qPort seg else kPort seg) i = fp v ∧
      if i % 256 = 0 then v = WideScoreWords.headWord query else IsZero v

structure Data (seg : Segment) (s : State Word) : Prop where
  probability : MemoryAs s (pPort seg) (8 * area seg) (fun i => fp (Softmax.probabilityWord seg i))
  weights : MemoryAs s (wPort seg) (8 * area seg) (fun i => bf (Narrow.narrowedWord seg i))
  query : Wide s seg Bool.true
  key : Wide s seg Bool.false

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateProbabilities
