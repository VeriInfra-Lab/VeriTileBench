import bench.bug_detection.tasks.attn_fa_bf16_accum.Proofs.FP.Stages

namespace VeriTile.Triton.FP.AttentionBF16Accum
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.OnlineSoftmax (profile dot32)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem setup_mem (rest : Algebra Carrier) (seq : Nat) (s : State Carrier) :
    (Generic.setupExecution (profile rest) (VeriTile.Triton.FP.OnlineSoftmax.dot16 rest)
      (VeriTile.Triton.FP.OnlineSoftmax.dot16_available rest) seq width s).val.mem=s.mem := by
  simp only [Generic.setupExecution]

theorem matrix_read {α : Type} (rows cols : Nat) (region : RegionName)
    (values : TileIndex [rows,cols] → Cell α) (s : State α) (i : TileIndex [rows,cols]) :
    ((TileShape.allIndices [rows,cols]).foldl
      (fun t j=>t.write region (j.1.val*cols+j.2.1.val) (values j)) s).mem
        region (i.1.val*cols+i.2.1.val)=values i := by
  simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
    DenseTile.read [rows,cols] region values s i

theorem original_written (rest : Algebra Carrier) (seq : Nat) (s : State Carrier)
    (ready : ProbabilityRegisters rest seq s) (i : TileIndex [seq,width]) :
    (originalStage rest seq s ready).val.mem "out" (i.1.val*width+i.2.1.val)=
      Cell.mk .bf16 (originalResult rest seq s.mem i) := by
  simp only [originalStage, originalResult, vValues, ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex]
  exact matrix_read seq width "out" _ _ i

theorem probabilities_written (rest : Algebra Carrier) (seq : Nat) (s : State Carrier)
    (ready : ProbabilityRegisters rest seq s) (i : TileIndex [seq,seq]) :
    (initStage rest seq s ready).val.mem "probabilities" (i.1.val*seq+i.2.1.val)=
      Cell.mk .bf16 (narrowProbabilities rest seq s.mem i) := by
  simp only [initStage,narrowProbabilities,ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex]
  exact matrix_read seq seq "probabilities" _ _ i

theorem init_frame (rest : Algebra Carrier) (seq : Nat) (s : State Carrier)
    (ready : ProbabilityRegisters rest seq s) (q : RegionName) (i : Nat) (other : q≠"probabilities") :
    (initStage rest seq s ready).val.mem q i=s.mem q i := by
  simp only [initStage]
  exact DenseTile.matrix_frame seq seq "probabilities" _ _ q i (Or.inl other)

theorem candidate_written (rest : Algebra Carrier) (seq : Nat) (s : State Carrier)
    (acc : Values Carrier .bf16 [seq,width]) (ready : AccumulatorRegisters rest seq s acc)
    (i : TileIndex [seq,width]) :
    (finishStage rest seq s acc ready).val.mem "out" (i.1.val*width+i.2.1.val)=Cell.mk .bf16 (acc i) := by
  simp only [finishStage,Broadcast.leftIndex,Broadcast.rightIndex]
  exact matrix_read seq width "out" _ _ i

#axiomsClean original_written
#axiomsClean probabilities_written
#axiomsClean init_frame
#axiomsClean candidate_written
end
end VeriTile.Triton.FP.AttentionBF16Accum
