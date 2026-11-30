import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.IndexCut

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

def indexRanging (d : Scratch) : List ComputeStmt :=
  indexRankStart d ++ [.forRangeDyn indexRanks.other (.constNat 0) (.constNat 4096) (.constNat 1) (indexRankLoop d)]

def indexSelecting (d : Scratch) : List ComputeStmt :=
  indexRanging d ++ (indexCutStart d ++
    [.forRangeDyn indexCuts.cutoff (.constNat 0) (.constNat 4096) (.constNat 1) (indexCutLoop d)])

theorem index_code (d : Scratch) : (stage4 d).surfaceBody=indexSelecting d++indexCutTail d := by
  rw [indexRank_split,indexCut_split]
  simp only [indexSelecting,indexRanging,List.append_assoc]

theorem index_ranks {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 1048576≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 1048576, (s.mem d.clean i.val).read .bf16=vals i) :
    ∃ t, Trace (model rest eq lt) b (indexRanging d) s t ∧
      RankReady indexRanks d t vals (computeRank eq lt vals 4096) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let setup := indexRankSetup M d s
  have ready : RankReady indexRanks d setup.val vals (computeRank eq lt vals 0) :=
    indexRank_setup_ready M d s vals read
  have next (cur : Nat) (z : State α) (_ : cur<4096)
      (ok : RankReady indexRanks d z vals (computeRank eq lt vals cur)) :
      ∃ t, run M (indexRankLoop d) (z.setReg indexRanks.other .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (indexRankLoop d) (z.setReg indexRanks.other .nat [] (fun _=>cur)) ∧
        RankReady indexRanks d t vals (computeRank eq lt vals (cur+1)) ∧ t.mem=z.mem := by
    let out := indexRankStep rest eq lt d z vals (computeRank eq lt vals cur) cur ok
    refine ⟨out.val,out.property,indexRank_step_safe rest eq lt d z vals _ cur ok b bound,?_,rfl⟩
    rw [rank_succ]
    exact indexRank_step_ready rest eq lt d z vals _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := loop_verified rest eq lt b d indexRanks (indexRankLoop d)
    vals 4096 next 0 (by decide) setup.val ready
  exact ⟨t,Trace.concat ⟨setup.property,indexRank_setup_safe M d s b bound⟩
    (Trace.rangeStmt ran safe),reg,mem⟩

theorem index_selects {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 1048576≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 1048576, (s.mem d.clean i.val).read .bf16=vals i) :
    let chosen := selectedRanks (computeRank eq lt vals 4096)
    ∃ t, Trace (model rest eq lt) b (indexSelecting d) s t ∧
      CutReady indexRanks indexCuts t chosen (computeCut chosen 4096) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let ranks := computeRank eq lt vals 4096
  let chosen := selectedRanks ranks
  obtain ⟨ranked,rankTrace,rankReady,rankMem⟩ := index_ranks rest eq lt d s b bound vals read
  let setup := indexCutSetup M d ranked vals ranks rankReady
  have ready : CutReady indexRanks indexCuts setup.val chosen (computeCut chosen 0) :=
    indexCut_setup_ready M d ranked vals ranks rankReady
  have next (cur : Nat) (z : State α) (_ : cur<4096)
      (ok : CutReady indexRanks indexCuts z chosen (computeCut chosen cur)) :
      ∃ t, run M (indexCutLoop d) (z.setReg indexCuts.cutoff .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (indexCutLoop d) (z.setReg indexCuts.cutoff .nat [] (fun _=>cur)) ∧
        CutReady indexRanks indexCuts t chosen (computeCut chosen (cur+1)) ∧ t.mem=z.mem := by
    let out := indexCutStep M d z chosen (computeCut chosen cur) cur ok
    refine ⟨out.val,out.property,indexCut_step_safe M d z chosen _ cur ok b,?_,rfl⟩
    rw [cut_succ]
    exact indexCut_step_ready M d z chosen _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := cut_loop M b indexRanks indexCuts (indexCutLoop d)
    chosen 4096 next 0 (by decide) setup.val ready
  refine ⟨t,Trace.concat rankTrace
    (Trace.concat ⟨setup.property,indexCut_setup_safe M d ranked vals ranks rankReady b⟩
      (Trace.rangeStmt ran safe)),reg,?_⟩
  exact mem.trans ((indexCut_setup_memory M d ranked vals ranks rankReady).trans rankMem)

#axiomsClean index_code
#axiomsClean index_selects
end
end VeriTile.Triton.FP.StableTopKScratch
