import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.PairedSort
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.RoutingStages
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.ScatterStage

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair StageResult)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MaskedSeqAuxBackward
open StageSources

noncomputable section
set_option maxRecDepth 22000

def zeros11 : RegionPair := ⟨"vto_copy_1", "candidate_vto_copy_1", 512⟩
def scatter12 : RegionPair := ⟨"vscatter", "candidate_vscatter", 512⟩
def present13 : RegionPair := ⟨"vto_copy_2", "candidate_vto_copy_2", 512⟩

def scatterOriginalNames : Scatter.Names := ⟨originalSort.index, zeros11.original, scatter12.original⟩
def scatterCandidateNames : Scatter.Names := ⟨candidateSort.index, zeros11.candidate, scatter12.candidate⟩

theorem original12_source : originalStages[12]! = Scatter.code scatterOriginalNames := rfl
theorem candidate12_source : candidateStages[12]! = Scatter.code scatterCandidateNames := rfl

theorem scatter_address_fits (row lane : Nat) : Scatter.address row lane < 512 := by
  have rowBound : row / 16 % 32 < 32 := Nat.mod_lt _ (by decide)
  have laneBound : lane % 16 < 16 := Nat.mod_lt _ (by decide)
  unfold Scatter.address
  omega

theorem same_scatter_total (s t : State Word)
    (sameZero : zeros11.ReadsAgree s t) (sameIndex : written10.ReadsAgree s t)
    (row stop : Nat) :
    Scatter.total scatterOriginalNames s row stop = Scatter.total scatterCandidateNames t row stop := by
  induction stop with
  | zero =>
    have seed := sameZero (Scatter.address row row) (scatter_address_fits row row)
    simp only [Scatter.total, List.range_zero, List.foldl_nil]
    change (s.mem zeros11.original _).read .int = (t.mem zeros11.candidate _).read .int
    rw [seed]
  | succ lane ih =>
    have index := sameIndex (Scatter.address row lane) (scatter_address_fits row lane)
    rw [Scatter.total_succ, Scatter.total_succ, ih]
    change (if (s.mem written10.original _).read .int = _ then _
      else Scatter.total scatterCandidateNames t row lane) =
      (if (t.mem written10.candidate _).read .int = _ then _
      else Scatter.total scatterCandidateNames t row lane)
    rw [index]

theorem pairedStage12 (rest : Algebra Word) (bounds : RegionName → Nat) (s t : State Word)
    (zeroA : 512 ≤ bounds zeros11.original) (indexA : 512 ≤ bounds written10.original)
    (writeA : 512 ≤ bounds scatter12.original)
    (zeroB : 512 ≤ bounds zeros11.candidate) (indexB : 512 ≤ bounds written10.candidate)
    (writeB : 512 ≤ bounds scatter12.candidate)
    (sameZero : zeros11.ReadsAgree s t) (sameIndex : written10.ReadsAgree s t) :
    ∃ a b, StageResult (model rest) bounds originalStages[12]! candidateStages[12]! scatter12 s t a b := by
  obtain ⟨a, ra, sa, va, fa⟩ :=
    Scatter.execute scatterOriginalNames (model rest) bounds zeroA indexA writeA s
  obtain ⟨b, rb, sb, vb, fb⟩ :=
    Scatter.execute scatterCandidateNames (model rest) bounds zeroB indexB writeB t
  rw [original12_source, candidate12_source]
  refine ⟨a, b, ⟨ra, sa⟩, ⟨rb, sb⟩, ?_, fa, fb⟩
  intro i inside
  change a.mem scatter12.original i = b.mem scatter12.candidate i
  exact (va ⟨i, inside⟩).trans
    ((congrArg (Cell.mk (α := Word) .int) (same_scatter_total s t sameZero sameIndex i 2)).trans
      (vb ⟨i, inside⟩).symm)

#axiomsClean pairedStage12

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
