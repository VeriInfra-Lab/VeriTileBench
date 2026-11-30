import bench.bug_detection.tasks.ben_chunked_reduction.Proofs.FP.ChunkPlan
import bench.bug_detection.tasks.ben_chunked_reduction.Proofs.FP.Witness
import VeriTile.Triton.Float.ScalarArithmeticModel

namespace VeriTile.Bench.BugDetection.ben_chunked_reduction.SmallDomain
open VeriTile Triton FP.Structural FP.Equational
open ben_mask_add_vs_fill.SourceGraph (Carrier value16 value32 zero16 zero32 one32)
open _root_.VeriTile.Triton.FP.ChunkedReduction (model witnessState witnessBounds)
noncomputable section

def initial : State Carrier := {witnessState with
  mem := fun name _ => if name = "weight" then .mk .real (value32 zero32)
    else .mk .bf16 (value16 zero16)}

def vals : (IO.FP.io Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))
  · exact fun _ => value16 zero16
  · exact fun _ => value32 zero32

def bitValue (b : Bool) : Carrier := value32 (if b then one32 else zero32)

/-- Only +0 and +1 qualify as finite rule operands. Division also requires +1. -/
def domain : FP.Guarded.Domain Carrier
  | .finite => fun x => ∃ b : Bool, x = bitValue b
  | .positive | .nonzero => fun x => x = bitValue Bool.true

private theorem scalarOne (rest : Algebra Carrier) :
    FP.ScalarArithmetic.one (model rest) = value32 one32 := by
  unfold FP.ScalarArithmetic.one
  norm_num [model, rmsnorm_w_fp16_roundtrip.SourceGraph.model,
    attn_no_max_sub_fp16.SourceGraph.model, ben_mask_add_vs_fill.SourceGraph.model,
    ben_mask_add_vs_fill.SourceGraph.base, ben_bias_addmm.SourceGraph.model,
    VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.word, show FloatDType.real ≠ .bf16 by decide]

open FP.ScalarArithmetic in
/-- Every arithmetic candidate is an exact guarded fragment on this domain. -/
theorem arithmetic_atom (rest : Algebra Carrier) (atom : Atom) :
    FP.FragmentSound (model rest) domain (lhs atom) (rhs atom) := by
  apply fragmentSound_of_values
  intro a b c h
  have addWord (a b : Carrier) : add (model rest) a b = value32 (FP.add .ieeeValue a.2 b.2) := rfl
  have subWord (a b : Carrier) : sub (model rest) a b = value32 (FP.sub .ieeeValue a.2 b.2) := rfl
  have mulWord (a b : Carrier) : mul (model rest) a b = value32 (FP.mul .ieeeValue a.2 b.2) := rfl
  have divWord (a b : Carrier) : div (model rest) a b = value32 (FP.div .ieeeValue a.2 b.2) := rfl
  have zeroWord : zero (model rest) = value32 zero32 := FP.ChunkedReduction.seed_zero rest 1 0
  cases atom <;> simp only [Inputs, domain] at h
  case' addCommute | mulCommute | cancel =>
    rcases h with ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    cases i <;> cases j
  case' addAssociate | mulAssociate | mulDistribute =>
    rcases h with ⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩⟩
    cases i <;> cases j <;> cases k
  case' addZero | mulOne | divOne =>
    obtain ⟨i, rfl⟩ := h
    cases i
  case' divMulRcp =>
    rcases h with ⟨⟨i, rfl⟩, _, rfl⟩
    cases i
  case' mulRcpCancel =>
    obtain ⟨_, rfl⟩ := h
  all_goals simp only [leftValue, rightValue, addWord, subWord, mulWord, divWord, zeroWord, scalarOne]
  all_goals decide +kernel

open FP.ScalarArithmetic in
theorem admitted_entries (rest : Algebra Carrier) (R : Rules) (entry) (member : entry ∈ R.assumptions) :
    List.Forall₂ (FP.FragmentSound (model rest) domain) entry.rule.lhs entry.rule.rhs := by
  obtain ⟨atom, _, found⟩ := List.mem_filterMap.mp member
  unfold Atom.entry? at found
  split at found
  · cases found
  cases report : atom.report? with
  | none => simp [report] at found
  | some row =>
    simp only [report, Option.map_some, Option.some.injEq] at found
    subst entry
    exact .cons (arithmetic_atom rest atom) .nil

private theorem tree_zero (rest : Algebra Carrier) (r : Fin 16) (t : ReductionTree 2048) :
    FP.ScalarReduction.value (model rest) (ChunkPlan.squares (model rest) initial r)
      (FP.ScalarArithmetic.zero (model rest)) t = value32 zero32 := by
  induction t with
  | input j =>
    change value32 (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue zero16)
      (FP.cast .fp32 .ieeeValue zero16)) = value32 zero32
    decide +kernel
  | zero => exact FP.ChunkedReduction.seed_zero rest 1 0
  | add x y hx hy =>
    rw [FP.ScalarReduction.value, hx, hy]
    exact congrArg value32 ben_mask_add_vs_fill.SourceGraph.zero_add_zero

theorem input_contract (rest : Algebra Carrier) (plans : Schedules) :
    IO.FP.admissible vals ∧ (IO.FP.io Carrier).InBounds witnessBounds vals ∧
    (IO.FP.io Carrier).InputCells vals initial ∧ ChunkPlan.FiniteOperands (model rest) domain plans initial := by
  refine ⟨trivial, FP.ChunkedReduction.witness_in_bounds, ?_, ?_⟩
  · intro i j active
    fin_cases i <;> rfl
  · intro r t _
    exact ⟨Bool.false, tree_zero rest r t⟩

#axiomsClean admitted_entries
#axiomsClean arithmetic_atom
#axiomsClean input_contract
end
end VeriTile.Bench.BugDetection.ben_chunked_reduction.SmallDomain
