import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseSavedParameters
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.CandidatePair

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseSavedReadback

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp one16 sixteen16 sixteen32 inverse16 queryWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters (Inputs)

noncomputable section
set_option maxRecDepth 32500
set_option maxHeartbeats 6200000
attribute [local irreducible] relabel Transfers

inductive Side where
  | original | candidate

def Side.body : Side → List ComputeStmt
  | .original => Kernels.original.surfaceBody
  | .candidate => Kernels.candidate.surfaceBody

def Side.scratch : Side → String
  | .original => ""
  | .candidate => "candidate_"

private def Side.names : Side → Renaming
  | .original => SparseReferenceStart.names
  | .candidate => CandidateOverflowPrefix.names

inductive Port where
  | queryInput | queryNorm | keyInput | keyNorm | queryGain | keyGain | queryWeight | queryHeads | keyWeight

def Port.region (scratch : String) : Port → RegionName
  | .queryInput => ⟨scratch ++ "vto_copy_16"⟩
  | .queryNorm => ⟨scratch ++ "vrsqrt"⟩
  | .keyInput => ⟨scratch ++ "vto_copy_18"⟩
  | .keyNorm => ⟨scratch ++ "vrsqrt_1"⟩
  | .queryGain => ⟨scratch ++ "vto_copy_1"⟩
  | .keyGain => ⟨scratch ++ "vto_copy_4"⟩
  | .queryWeight => ⟨scratch ++ "vto_copy"⟩
  | .queryHeads => ⟨scratch ++ "vto_copy_2"⟩
  | .keyWeight => ⟨scratch ++ "vto_copy_3"⟩

def Port.size : Port → Nat
  | .queryInput => 65536
  | .queryNorm => 256
  | .keyInput => 131072
  | .keyNorm => 256
  | .queryGain => 256
  | .keyGain => 512
  | .queryWeight => 131072
  | .queryHeads => 393216
  | .keyWeight => 294912

def Port.word (p : Port) (i : Nat) : Cell Word :=
  match p with
  | .queryInput => fp sixteen32
  | .queryNorm => fp inverse16
  | .keyInput => fp sixteen32
  | .keyNorm => fp inverse16
  | .queryGain => bf one16
  | .keyGain => bf keyLatent
  | .queryWeight => bf (if i % 512 = 0 then sixteen16 else plus16)
  | .queryHeads => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16)
  | .keyWeight => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16)

def Snapshot (scratch : String) (s : State Word) : Prop :=
  ∀ p : Port, MemoryAs s (p.region scratch) p.size p.word

theorem ofDonor {s : State Word} (data : local_mla_fa4_absorb_dx.CandidateSavedState.Saved s) :
    Snapshot "candidate_" s := by
  intro p
  cases p with
  | queryInput => exact data.queryInput
  | queryNorm => exact data.queryNorm
  | keyInput => exact data.keyInput
  | keyNorm => exact data.keyNorm
  | queryGain => exact data.queryGain
  | keyGain => exact data.keyGain
  | queryWeight => exact data.queryWeight
  | queryHeads => exact data.queryHeads
  | keyWeight => exact data.keyWeight

theorem toDonor {s : State Word} (data : Snapshot "candidate_" s) :
    local_mla_fa4_absorb_dx.CandidateSavedState.Saved s :=
  ⟨data .queryInput, data .queryNorm, data .keyInput, data .keyNorm, data .queryGain, data .keyGain, data .queryWeight, data .queryHeads, data .keyWeight⟩

private abbrev former := CandidateOverflowPrefix.former
private abbrev limits := BufferBounds.bounds
private abbrev common := CandidateOverflowPrefix.donorBody
private abbrev engine := local_mla_fa4_absorb_dx.CandidateScores.backend

theorem at_prefix (rest : Algebra Word) (side : Side) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (engine rest) limits (side.body.take 256) s t ∧ Snapshot side.scratch t := by
  let names := side.names
  let seed := relabel names.symm s
  have initial : Inputs seed :=
    ⟨source_memory (names := names) (by cases side <;> decide +kernel) input.wq,
      source_memory (names := names) (by cases side <;> decide +kernel) input.gq,
      source_memory (names := names) (by cases side <;> decide +kernel) input.projQ,
      source_memory (names := names) (by cases side <;> decide +kernel) input.wk,
      source_memory (names := names) (by cases side <;> decide +kernel) input.gk,
      source_memory (names := names) (by cases side <;> decide +kernel) input.projK,
      source_memory (names := names) (by cases side <;> decide +kernel) input.wo,
      source_memory (names := names) (by cases side <;> decide +kernel) input.tokens⟩
  obtain ⟨u, commonRun, data⟩ := SparseQueryComputation.throughRotation
    (local_mla_fa4_absorb_dx.CandidateScores.argument rest) seed initial
  have saved := ofDonor (SparseSavedParameters.retain rest seed u initial commonRun data)
  have bound : Transfers (engine rest) former (sourceBounds names limits) (common.take 256) := by
    cases side
    · exact SparseReferenceStart.bounded _
    · exact CandidateOverflowPrefix.Block.bounded _
  have binding : ProgramCorrespondence names (common.take 256) (side.body.take 256) := by
    cases side
    · exact SparseReferenceStart.binding
    · exact CandidateOverflowPrefix.Block.correspondence
  have actual := binding.transfer_trace (engine rest) limits s u commonRun.ran (trace _ former _ _ bound _ commonRun.safe)
  refine ⟨relabel names u, actual, ?_⟩
  intro p
  exact target_memory (names := names) (by cases side <;> cases p <;> decide +kernel) (saved p)

def Side.tailDistance : Side → Nat
  | .original => 406
  | .candidate => 555

theorem before_tail (rest : Algebra Word) (side : Side) (s t : State Word) (input : Inputs s)
    (whole : Trace (engine rest) limits (side.body.take (256 + side.tailDistance)) s t) :
    Snapshot side.scratch t := by
  obtain ⟨a, first, data⟩ := at_prefix rest side s input
  intro p
  exact SparsePrefixReadback.carry (body := side.body) (start := 256)
    (count := side.tailDistance) first whole _
    (by cases side <;> cases p <;> decide +kernel) (data p)

#axiomsClean at_prefix
#axiomsClean before_tail
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseSavedReadback
