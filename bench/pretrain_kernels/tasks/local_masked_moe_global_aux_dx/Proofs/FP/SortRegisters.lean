import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.SortCut

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.SortExecution

open VeriTile Triton
open VeriTile.Triton.FP.MaskedSeqAuxBackward.Sort (RankNames CutNames)

inductive Register where
  | rowIndex | lane | rowValues | rank | other | otherValue | otherNaN | rowNaN
  | strict | equal | selected | value | cutoff
  deriving DecidableEq

def Register.suffix : Register → String
  | .rowIndex => "_z"
  | .lane => "_lane"
  | .rowValues => "_row_values"
  | .rank => "_rank"
  | .other => "_other"
  | .otherValue => "_other_value"
  | .otherNaN => "_other_nan"
  | .rowNaN => "_row_nan"
  | .strict => "_strict"
  | .equal => "_equal"
  | .selected => "_selected"
  | .value => "_value"
  | .cutoff => "_cutoff"

def reg (stem : String) (r : Register) : RegName := stem ++ r.suffix

theorem reg_eq_iff (stem : String) (a b : Register) : reg stem a = reg stem b ↔ a = b := by
  constructor
  · intro same
    have suffixes : a.suffix = b.suffix := (String.append_right_inj stem).mp same
    cases a <;> cases b <;> simp_all [Register.suffix]
  · rintro rfl
    rfl

def rankRegisters (stem : String) : RankNames :=
  ⟨reg stem .rowIndex, reg stem .lane, reg stem .rowValues, reg stem .rank, reg stem .other⟩

def cutRegisters (stem : String) : CutNames :=
  ⟨reg stem .selected, reg stem .value, reg stem .cutoff⟩

#axiomsClean reg_eq_iff

end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.SortExecution
