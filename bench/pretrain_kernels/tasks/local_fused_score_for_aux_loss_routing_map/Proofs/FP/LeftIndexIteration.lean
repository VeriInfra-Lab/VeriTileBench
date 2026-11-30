import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.SortSource
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.LeftIndexCut
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

def auxLeftIndexRanging (d : Scratch) : List ComputeStmt :=
  auxLeftIndexRankStart d ++ [.forRangeDyn auxLeftIndexRanks.other (.constNat 0) (.constNat 128) (.constNat 1) (auxLeftIndexRankLoop d)]

def auxLeftIndexSelecting (d : Scratch) : List ComputeStmt :=
  auxLeftIndexRanging d ++ (auxLeftIndexCutStart d ++
    [.forRangeDyn auxLeftIndexCuts.cutoff (.constNat 0) (.constNat 128) (.constNat 1) (auxLeftIndexCutLoop d)])

theorem auxLeftIndex_code (d : Scratch) : (auxLeftSortedIndex d).surfaceBody=auxLeftIndexSelecting d++auxLeftIndexCutTail d := by
  rw [auxLeftIndexRank_split,auxLeftIndexCut_split]
  simp only [auxLeftIndexSelecting,auxLeftIndexRanging,List.append_assoc]

theorem auxLeftIndex_ranks {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    ∃ t, Trace (model rest eq lt) b (auxLeftIndexRanging d) s t ∧
      RankReady auxLeftIndexRanks d t vals (computeRank eq lt vals 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let setup := auxLeftIndexRankSetup M d s
  have ready : RankReady auxLeftIndexRanks d setup.val vals (computeRank eq lt vals 0) :=
    auxLeftIndexRank_setup_ready M d s vals read (load_identity rest eq lt)
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : RankReady auxLeftIndexRanks d z vals (computeRank eq lt vals cur)) :
      ∃ t, run M (auxLeftIndexRankLoop d) (z.setReg auxLeftIndexRanks.other .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (auxLeftIndexRankLoop d) (z.setReg auxLeftIndexRanks.other .nat [] (fun _=>cur)) ∧
        RankReady auxLeftIndexRanks d t vals (computeRank eq lt vals (cur+1)) ∧ t.mem=z.mem := by
    let out := auxLeftIndexRankStep rest eq lt d z vals (computeRank eq lt vals cur) cur ok
    refine ⟨out.val,out.property,auxLeftIndexRank_step_safe rest eq lt d z vals _ cur ok b bound,?_,rfl⟩
    rw [rank_succ]
    exact auxLeftIndexRank_step_ready rest eq lt d z vals _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := loop_verified rest eq lt b d auxLeftIndexRanks (auxLeftIndexRankLoop d)
    vals 128 next 0 (by decide) setup.val ready
  exact ⟨t,Trace.concat ⟨setup.property,auxLeftIndexRank_setup_safe M d s b bound⟩
    (Trace.rangeStmt ran safe),reg,mem⟩

theorem auxLeftIndex_selects {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    let chosen := selectedRanks (computeRank eq lt vals 128)
    ∃ t, Trace (model rest eq lt) b (auxLeftIndexSelecting d) s t ∧
      CutReady auxLeftIndexRanks auxLeftIndexCuts t chosen (computeCut chosen 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let ranks := computeRank eq lt vals 128
  let chosen := selectedRanks ranks
  obtain ⟨ranked,rankTrace,rankReady,rankMem⟩ := auxLeftIndex_ranks rest eq lt d s b bound vals read
  let setup := auxLeftIndexCutSetup M d ranked vals ranks rankReady
  have ready : CutReady auxLeftIndexRanks auxLeftIndexCuts setup.val chosen (computeCut chosen 0) :=
    auxLeftIndexCut_setup_ready M d ranked vals ranks rankReady
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : CutReady auxLeftIndexRanks auxLeftIndexCuts z chosen (computeCut chosen cur)) :
      ∃ t, run M (auxLeftIndexCutLoop d) (z.setReg auxLeftIndexCuts.cutoff .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (auxLeftIndexCutLoop d) (z.setReg auxLeftIndexCuts.cutoff .nat [] (fun _=>cur)) ∧
        CutReady auxLeftIndexRanks auxLeftIndexCuts t chosen (computeCut chosen (cur+1)) ∧ t.mem=z.mem := by
    let out := auxLeftIndexCutStep M d z chosen (computeCut chosen cur) cur ok
    refine ⟨out.val,out.property,auxLeftIndexCut_step_safe M d z chosen _ cur ok b,?_,rfl⟩
    rw [cut_succ]
    exact auxLeftIndexCut_step_ready M d z chosen _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := cut_loop M b auxLeftIndexRanks auxLeftIndexCuts (auxLeftIndexCutLoop d)
    chosen 128 next 0 (by decide) setup.val ready
  refine ⟨t,Trace.concat rankTrace
    (Trace.concat ⟨setup.property,auxLeftIndexCut_setup_safe M d ranked vals ranks rankReady b⟩
      (Trace.rangeStmt ran safe)),reg,?_⟩
  exact mem.trans ((auxLeftIndexCut_setup_memory M d ranked vals ranks rankReady).trans rankMem)

#axiomsClean auxLeftIndex_code
#axiomsClean auxLeftIndex_selects
end
end VeriTile.Triton.FP.RouterScratch
