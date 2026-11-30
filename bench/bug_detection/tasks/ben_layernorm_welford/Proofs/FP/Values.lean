import bench.bug_detection.tasks.ben_layernorm_welford.Proofs.FP.Original
import bench.bug_detection.tasks.ben_layernorm_welford.Proofs.FP.Candidate
import bench.bug_detection.tasks.ben_layernorm_welford.Proofs.FP.Reductions

namespace VeriTile.Triton.FP.LayerNormWelford
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

theorem prefix_mem (rest : Algebra Carrier) (rows : Nat) (s : State Carrier) :
    (initialStage rest rows s).val.mem=s.mem := by
  simp only [initialStage]

theorem iteration_mem (rest : Algebra Carrier) (rows count chunk : Nat) (s : State Carrier)
    (fixed : SampleRegisters rows count s) :
    (iterate rest rows count chunk s fixed).val.mem=s.mem := by
  simp only [iterate]

theorem initial_registers (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (sample : SampleMemory s) : SampleRegisters rows 256 (initialStage rest rows s).val := by
  constructor
  all_goals
    simp [initialStage,State.setReg,sample.data,sample.weights,read_written,constant_load,
      ofFloat,toFloat,from_nat,widen,whole_sum_const,sum_const,chunk_sum,div,averaged_chunk,
      sub,mul,centered_chunk,zero_square,sum_zero,chunk_literal,bop,id_eq]
  case mean =>
    change uniformMean rest rows 256=_
    exact chunk_mean rest rows
  case squaredDeviation =>
    change uniformM2 rest rows 256=_
    exact chunk_m2 rest rows

theorem iteration_registers (rest : Algebra Carrier) (rows chunk : Nat)
    (beginning : 1≤chunk) (limit : chunk<8) (s : State Carrier)
    (fixed : SampleRegisters rows (chunk*256) s) (sample : SampleMemory s) :
    SampleRegisters rows ((chunk+1)*256) (iterate rest rows (chunk*256) chunk s fixed).val := by
  constructor
  all_goals
    simp [iterate,State.setReg,fixed.row,fixed.column,fixed.chunkColumn,fixed.weight,
      fixed.countValue,fixed.mean,fixed.squaredDeviation,sample.data,read_written,
      ofFloat,toFloat,from_nat,widen,whole_sum_const,sum_const,chunk_sum,div,averaged_chunk,sub,mul,add,
      centered_chunk,zero_square,sum_zero,step_mean _ beginning limit,step_m2 _ beginning limit,
      Nat.add_mul,chunk_literal,bop,id_eq]
  case mean =>
    change nextMean rest rows chunk=_
    exact next_mean_word rest rows chunk beginning limit
  case squaredDeviation =>
    change nextM2 rest rows chunk=_
    exact next_m2_word rest rows chunk beginning limit
  case countValue => rfl

theorem original_output (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (sample : SampleMemory s) (off : Nat) (inside : off<rows*2048) :
    (originalExecution (model rest) rows s).val.mem "out" off=Cell.mk .bf16 (value16 nanOutput) := by
  simp only [originalExecution]
  rw [FP.DenseTile.matrix_at_explicit rows 2048 "out" _ _ off inside]
  simp [sample.data,sample.weights,sample.bias,read_written,constant_load,same_precision,
    ofFloat,toFloat,widen,narrow,from_nat,width_literal,epsilon_literal,div,add,sub,mul,
    whole_sum_const,sum_const,full_sum,width_integer_literal,bop,original_mean,original_centered,original_square,sum_inf,original_variance,
    posinf_rsqrt,original_normalized,original_result,id_eq]
  let r := (FP.DenseTile.matrixIndex rows 2048 off inside).1
  change originalLane rest rows (r,0,PUnit.unit)=value16 nanOutput
  exact original_lane_word rest rows (r,0,PUnit.unit)

theorem candidate_output (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (fixed : SampleRegisters rows 2048 s) (sample : SampleMemory s) (off : Nat) (inside : off<rows*2048) :
    (finish rest rows 2048 s fixed).val.mem "out" off=Cell.mk .bf16 (value16 positiveOutput) := by
  simp only [finish]
  rw [FP.DenseTile.matrix_at_explicit rows 2048 "out" _ _ off inside]
  simp [sample.data,sample.bias,read_written,constant_load,same_precision,
    ofFloat,toFloat,widen,narrow,from_nat,width_literal,epsilon_literal,div,add,sub,mul,
    centered_chunk,divide_zero_final,candidate_variance,eps_rsqrt,candidate_normalized,candidate_result,id_eq]
end
end VeriTile.Triton.FP.LayerNormWelford
