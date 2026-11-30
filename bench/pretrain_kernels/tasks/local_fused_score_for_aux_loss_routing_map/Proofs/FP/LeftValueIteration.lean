import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.SortSource
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.LeftValueCut
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

def auxLeftValueRanging (d : Scratch) : List ComputeStmt :=
  auxLeftValueRankStart d ++ [.forRangeDyn auxLeftValueRanks.other (.constNat 0) (.constNat 128) (.constNat 1) (auxLeftValueRankLoop d)]

def auxLeftValueSelecting (d : Scratch) : List ComputeStmt :=
  auxLeftValueRanging d ++ (auxLeftValueCutStart d ++
    [.forRangeDyn auxLeftValueCuts.cutoff (.constNat 0) (.constNat 128) (.constNat 1) (auxLeftValueCutLoop d)])

theorem auxLeftValue_code (d : Scratch) : (auxLeftSortedValue d).surfaceBody=auxLeftValueSelecting d++auxLeftValueCutTail d := by
  rw [auxLeftValueRank_split,auxLeftValueCut_split]
  simp only [auxLeftValueSelecting,auxLeftValueRanging,List.append_assoc]

theorem auxLeftValue_ranks {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    ∃ t, Trace (model rest eq lt) b (auxLeftValueRanging d) s t ∧
      RankReady auxLeftValueRanks d t vals (computeRank eq lt vals 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let setup := auxLeftValueRankSetup M d s
  have ready : RankReady auxLeftValueRanks d setup.val vals (computeRank eq lt vals 0) :=
    auxLeftValueRank_setup_ready M d s vals read (load_identity rest eq lt)
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : RankReady auxLeftValueRanks d z vals (computeRank eq lt vals cur)) :
      ∃ t, run M (auxLeftValueRankLoop d) (z.setReg auxLeftValueRanks.other .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (auxLeftValueRankLoop d) (z.setReg auxLeftValueRanks.other .nat [] (fun _=>cur)) ∧
        RankReady auxLeftValueRanks d t vals (computeRank eq lt vals (cur+1)) ∧ t.mem=z.mem := by
    let out := auxLeftValueRankStep rest eq lt d z vals (computeRank eq lt vals cur) cur ok
    refine ⟨out.val,out.property,auxLeftValueRank_step_safe rest eq lt d z vals _ cur ok b bound,?_,rfl⟩
    rw [rank_succ]
    exact auxLeftValueRank_step_ready rest eq lt d z vals _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := loop_verified rest eq lt b d auxLeftValueRanks (auxLeftValueRankLoop d)
    vals 128 next 0 (by decide) setup.val ready
  exact ⟨t,Trace.concat ⟨setup.property,auxLeftValueRank_setup_safe M d s b bound⟩
    (Trace.rangeStmt ran safe),reg,mem⟩

theorem auxLeftValue_selects {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    let chosen := selectedRanks (computeRank eq lt vals 128)
    ∃ t, Trace (model rest eq lt) b (auxLeftValueSelecting d) s t ∧
      CutReady auxLeftValueRanks auxLeftValueCuts t chosen (computeCut chosen 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let ranks := computeRank eq lt vals 128
  let chosen := selectedRanks ranks
  obtain ⟨ranked,rankTrace,rankReady,rankMem⟩ := auxLeftValue_ranks rest eq lt d s b bound vals read
  let setup := auxLeftValueCutSetup M d ranked vals ranks rankReady
  have ready : CutReady auxLeftValueRanks auxLeftValueCuts setup.val chosen (computeCut chosen 0) :=
    auxLeftValueCut_setup_ready M d ranked vals ranks rankReady
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : CutReady auxLeftValueRanks auxLeftValueCuts z chosen (computeCut chosen cur)) :
      ∃ t, run M (auxLeftValueCutLoop d) (z.setReg auxLeftValueCuts.cutoff .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (auxLeftValueCutLoop d) (z.setReg auxLeftValueCuts.cutoff .nat [] (fun _=>cur)) ∧
        CutReady auxLeftValueRanks auxLeftValueCuts t chosen (computeCut chosen (cur+1)) ∧ t.mem=z.mem := by
    let out := auxLeftValueCutStep M d z chosen (computeCut chosen cur) cur ok
    refine ⟨out.val,out.property,auxLeftValueCut_step_safe M d z chosen _ cur ok b,?_,rfl⟩
    rw [cut_succ]
    exact auxLeftValueCut_step_ready M d z chosen _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := cut_loop M b auxLeftValueRanks auxLeftValueCuts (auxLeftValueCutLoop d)
    chosen 128 next 0 (by decide) setup.val ready
  refine ⟨t,Trace.concat rankTrace
    (Trace.concat ⟨setup.property,auxLeftValueCut_setup_safe M d ranked vals ranks rankReady b⟩
      (Trace.rangeStmt ran safe)),reg,?_⟩
  exact mem.trans ((auxLeftValueCut_setup_memory M d ranked vals ranks rankReady).trans rankMem)

#axiomsClean auxLeftValue_code
#axiomsClean auxLeftValue_selects
end
end VeriTile.Triton.FP.RouterScratch
