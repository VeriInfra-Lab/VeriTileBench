import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.SortSource
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.RightIndexCut
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

def auxRightIndexRanging (d : Scratch) : List ComputeStmt :=
  auxRightIndexRankStart d ++ [.forRangeDyn auxRightIndexRanks.other (.constNat 0) (.constNat 128) (.constNat 1) (auxRightIndexRankLoop d)]

def auxRightIndexSelecting (d : Scratch) : List ComputeStmt :=
  auxRightIndexRanging d ++ (auxRightIndexCutStart d ++
    [.forRangeDyn auxRightIndexCuts.cutoff (.constNat 0) (.constNat 128) (.constNat 1) (auxRightIndexCutLoop d)])

theorem auxRightIndex_code (d : Scratch) : (auxRightSortedIndex d).surfaceBody=auxRightIndexSelecting d++auxRightIndexCutTail d := by
  rw [auxRightIndexRank_split,auxRightIndexCut_split]
  simp only [auxRightIndexSelecting,auxRightIndexRanging,List.append_assoc]

theorem auxRightIndex_ranks {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    ∃ t, Trace (model rest eq lt) b (auxRightIndexRanging d) s t ∧
      RankReady auxRightIndexRanks d t vals (computeRank eq lt vals 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let setup := auxRightIndexRankSetup M d s
  have ready : RankReady auxRightIndexRanks d setup.val vals (computeRank eq lt vals 0) :=
    auxRightIndexRank_setup_ready M d s vals read (load_identity rest eq lt)
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : RankReady auxRightIndexRanks d z vals (computeRank eq lt vals cur)) :
      ∃ t, run M (auxRightIndexRankLoop d) (z.setReg auxRightIndexRanks.other .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (auxRightIndexRankLoop d) (z.setReg auxRightIndexRanks.other .nat [] (fun _=>cur)) ∧
        RankReady auxRightIndexRanks d t vals (computeRank eq lt vals (cur+1)) ∧ t.mem=z.mem := by
    let out := auxRightIndexRankStep rest eq lt d z vals (computeRank eq lt vals cur) cur ok
    refine ⟨out.val,out.property,auxRightIndexRank_step_safe rest eq lt d z vals _ cur ok b bound,?_,rfl⟩
    rw [rank_succ]
    exact auxRightIndexRank_step_ready rest eq lt d z vals _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := loop_verified rest eq lt b d auxRightIndexRanks (auxRightIndexRankLoop d)
    vals 128 next 0 (by decide) setup.val ready
  exact ⟨t,Trace.concat ⟨setup.property,auxRightIndexRank_setup_safe M d s b bound⟩
    (Trace.rangeStmt ran safe),reg,mem⟩

theorem auxRightIndex_selects {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    let chosen := selectedRanks (computeRank eq lt vals 128)
    ∃ t, Trace (model rest eq lt) b (auxRightIndexSelecting d) s t ∧
      CutReady auxRightIndexRanks auxRightIndexCuts t chosen (computeCut chosen 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let ranks := computeRank eq lt vals 128
  let chosen := selectedRanks ranks
  obtain ⟨ranked,rankTrace,rankReady,rankMem⟩ := auxRightIndex_ranks rest eq lt d s b bound vals read
  let setup := auxRightIndexCutSetup M d ranked vals ranks rankReady
  have ready : CutReady auxRightIndexRanks auxRightIndexCuts setup.val chosen (computeCut chosen 0) :=
    auxRightIndexCut_setup_ready M d ranked vals ranks rankReady
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : CutReady auxRightIndexRanks auxRightIndexCuts z chosen (computeCut chosen cur)) :
      ∃ t, run M (auxRightIndexCutLoop d) (z.setReg auxRightIndexCuts.cutoff .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (auxRightIndexCutLoop d) (z.setReg auxRightIndexCuts.cutoff .nat [] (fun _=>cur)) ∧
        CutReady auxRightIndexRanks auxRightIndexCuts t chosen (computeCut chosen (cur+1)) ∧ t.mem=z.mem := by
    let out := auxRightIndexCutStep M d z chosen (computeCut chosen cur) cur ok
    refine ⟨out.val,out.property,auxRightIndexCut_step_safe M d z chosen _ cur ok b,?_,rfl⟩
    rw [cut_succ]
    exact auxRightIndexCut_step_ready M d z chosen _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := cut_loop M b auxRightIndexRanks auxRightIndexCuts (auxRightIndexCutLoop d)
    chosen 128 next 0 (by decide) setup.val ready
  refine ⟨t,Trace.concat rankTrace
    (Trace.concat ⟨setup.property,auxRightIndexCut_setup_safe M d ranked vals ranks rankReady b⟩
      (Trace.rangeStmt ran safe)),reg,?_⟩
  exact mem.trans ((auxRightIndexCut_setup_memory M d ranked vals ranks rankReady).trans rankMem)

#axiomsClean auxRightIndex_code
#axiomsClean auxRightIndex_selects
end
end VeriTile.Triton.FP.RouterScratch
