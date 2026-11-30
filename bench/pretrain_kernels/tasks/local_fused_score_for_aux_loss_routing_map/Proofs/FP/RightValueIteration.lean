import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.SortSource
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.RightValueCut
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

def auxRightValueRanging (d : Scratch) : List ComputeStmt :=
  auxRightValueRankStart d ++ [.forRangeDyn auxRightValueRanks.other (.constNat 0) (.constNat 128) (.constNat 1) (auxRightValueRankLoop d)]

def auxRightValueSelecting (d : Scratch) : List ComputeStmt :=
  auxRightValueRanging d ++ (auxRightValueCutStart d ++
    [.forRangeDyn auxRightValueCuts.cutoff (.constNat 0) (.constNat 128) (.constNat 1) (auxRightValueCutLoop d)])

theorem auxRightValue_code (d : Scratch) : (auxRightSortedValue d).surfaceBody=auxRightValueSelecting d++auxRightValueCutTail d := by
  rw [auxRightValueRank_split,auxRightValueCut_split]
  simp only [auxRightValueSelecting,auxRightValueRanging,List.append_assoc]

theorem auxRightValue_ranks {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    ∃ t, Trace (model rest eq lt) b (auxRightValueRanging d) s t ∧
      RankReady auxRightValueRanks d t vals (computeRank eq lt vals 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let setup := auxRightValueRankSetup M d s
  have ready : RankReady auxRightValueRanks d setup.val vals (computeRank eq lt vals 0) :=
    auxRightValueRank_setup_ready M d s vals read (load_identity rest eq lt)
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : RankReady auxRightValueRanks d z vals (computeRank eq lt vals cur)) :
      ∃ t, run M (auxRightValueRankLoop d) (z.setReg auxRightValueRanks.other .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (auxRightValueRankLoop d) (z.setReg auxRightValueRanks.other .nat [] (fun _=>cur)) ∧
        RankReady auxRightValueRanks d t vals (computeRank eq lt vals (cur+1)) ∧ t.mem=z.mem := by
    let out := auxRightValueRankStep rest eq lt d z vals (computeRank eq lt vals cur) cur ok
    refine ⟨out.val,out.property,auxRightValueRank_step_safe rest eq lt d z vals _ cur ok b bound,?_,rfl⟩
    rw [rank_succ]
    exact auxRightValueRank_step_ready rest eq lt d z vals _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := loop_verified rest eq lt b d auxRightValueRanks (auxRightValueRankLoop d)
    vals 128 next 0 (by decide) setup.val ready
  exact ⟨t,Trace.concat ⟨setup.property,auxRightValueRank_setup_safe M d s b bound⟩
    (Trace.rangeStmt ran safe),reg,mem⟩

theorem auxRightValue_selects {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=vals i) :
    let chosen := selectedRanks (computeRank eq lt vals 128)
    ∃ t, Trace (model rest eq lt) b (auxRightValueSelecting d) s t ∧
      CutReady auxRightValueRanks auxRightValueCuts t chosen (computeCut chosen 128) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let ranks := computeRank eq lt vals 128
  let chosen := selectedRanks ranks
  obtain ⟨ranked,rankTrace,rankReady,rankMem⟩ := auxRightValue_ranks rest eq lt d s b bound vals read
  let setup := auxRightValueCutSetup M d ranked vals ranks rankReady
  have ready : CutReady auxRightValueRanks auxRightValueCuts setup.val chosen (computeCut chosen 0) :=
    auxRightValueCut_setup_ready M d ranked vals ranks rankReady
  have next (cur : Nat) (z : State α) (_ : cur<128)
      (ok : CutReady auxRightValueRanks auxRightValueCuts z chosen (computeCut chosen cur)) :
      ∃ t, run M (auxRightValueCutLoop d) (z.setReg auxRightValueCuts.cutoff .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (auxRightValueCutLoop d) (z.setReg auxRightValueCuts.cutoff .nat [] (fun _=>cur)) ∧
        CutReady auxRightValueRanks auxRightValueCuts t chosen (computeCut chosen (cur+1)) ∧ t.mem=z.mem := by
    let out := auxRightValueCutStep M d z chosen (computeCut chosen cur) cur ok
    refine ⟨out.val,out.property,auxRightValueCut_step_safe M d z chosen _ cur ok b,?_,rfl⟩
    rw [cut_succ]
    exact auxRightValueCut_step_ready M d z chosen _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := cut_loop M b auxRightValueRanks auxRightValueCuts (auxRightValueCutLoop d)
    chosen 128 next 0 (by decide) setup.val ready
  refine ⟨t,Trace.concat rankTrace
    (Trace.concat ⟨setup.property,auxRightValueCut_setup_safe M d ranked vals ranks rankReady b⟩
      (Trace.rangeStmt ran safe)),reg,?_⟩
  exact mem.trans ((auxRightValueCut_setup_memory M d ranked vals ranks rankReady).trans rankMem)

#axiomsClean auxRightValue_code
#axiomsClean auxRightValue_selects
end
end VeriTile.Triton.FP.RouterScratch
