import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.SixCutoff
namespace VeriTile.Bench.PretrainKernels.local_fused_unpermute_padded.SixRanks
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

theorem published (rest : Algebra Word) (s : State Word) (h : Cut 128 s)
    (i : Fin 1536) (hs : Scores s) :
    (publish0Run rest s _ _ h).val.mem "candidate_vtopk_value" i.val = Cell.mk .real (store32 zero32) := by
  simp only [publish0Run]
  rw [FP.PointwiseScratch.dense_at 1536 "candidate_vtopk_value" _ _ _ i.isLt]
  have known := hs (token i) (target i).val (target i).isLt
  have wordZero : word (token i) (target i).val = store32 zero32 :=
    wantedZero _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have address : count 128 (i,PUnit.unit) = ((target i).val : Int) := by
    simp [count,Nat.min_eq_right (target i).isLt.le]
  simp only [integralMod,integralFloorDiv,bop,Broadcast.leftIndex,Broadcast.rightIndex,
    TileShape.dropInsertedIndex,ofFloat,toFloat,id_eq,address]
  change Cell.mk .real ((s.mem "parameter0" (token i * 128 + _)).read .real) = _
  have q := (target i).isLt
  have offset : Int.toNat (((target i).val : Int) % 4294967296) % 128 = (target i).val := by omega
  rw [offset,known,wordZero]

attribute [local irreducible] rank0Start cut0Setup publish0Run in
theorem execute_scores (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (cap : 32768≤b "parameter0") (output : 1536≤b "candidate_vtopk_value")
    (scores : Scores s)
    (unused : ∀ j, (s.mem "candidate_vtopk_value" j).read .real=store32 zero32) :
    ∃ out, Trace (model rest) b (stageCandidate0.surfaceBody) s out ∧
      (∀ j, (out.mem "candidate_vtopk_value" j).read .real=store32 zero32) ∧
      ∀ (r : RegionName) (j : Nat), r≠"candidate_vtopk_value" → out.mem r j=s.mem r j := by
  let start := rank0Start rest s
  have first : Trace (model rest) b blockCandidate00 s start.val :=
    ⟨start.property,rank0StartSafe rest s b cap⟩
  obtain ⟨ranked,rankTrace,rankedScores,rankFrame⟩ := loop_rank rest start.val b cap (begin_rank rest s scores)
  have ready := rankedScores.2
  let pick := cut0Setup rest ranked _ _ ready
  have picking : Trace (model rest) b blockCandidate01 ranked pick.val :=
    ⟨pick.property,cut0SetupSafe rest ranked _ _ ready b⟩
  obtain ⟨counted,cutTrace,valid,cutFrame⟩ := loop_cut rest pick.val b (begin_cut rest ranked rankedScores)
  let result := publish0Run rest counted _ _ valid
  have publish : Trace (model rest) b blockCandidate02 counted result.val :=
    ⟨result.property,publish0Safe rest counted _ _ valid b cap output⟩
  have initialFrame : start.val.mem=s.mem := by unfold start rank0Start; rfl
  have selectFrame : pick.val.mem=ranked.mem := by unfold pick cut0Setup; rfl
  have sameMem := cutFrame.trans (selectFrame.trans (rankFrame.trans initialFrame))
  have read : Scores counted := by
    intro row e he
    rw [sameMem]
    exact scores row e he
  refine ⟨result.val,?_,?_,?_⟩
  · simp only [piecesCandidate0,List.append_assoc]
    exact first.concat (rankTrace.concat (picking.concat (cutTrace.concat publish)))
  · intro j
    by_cases active : j<1536
    · have cell := published rest counted valid ⟨j,active⟩ read
      rw [cell]
      rfl
    · rw [publish0Frame rest counted _ _ valid "candidate_vtopk_value" j (Or.inr (Nat.le_of_not_lt active)),sameMem]
      exact unused j
  · intro r j other
    rw [publish0Frame rest counted _ _ valid r j (Or.inl other),sameMem]


#axiomsClean execute_scores
end
end VeriTile.Bench.PretrainKernels.local_fused_unpermute_padded.SixRanks
