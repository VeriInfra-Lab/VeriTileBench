import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.ValueCut

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

def valueRanging (d : Scratch) : List ComputeStmt :=
  valueRankStart d ++ [.forRangeDyn valueRanks.other (.constNat 0) (.constNat 4096) (.constNat 1) (valueRankLoop d)]

def valueSelecting (d : Scratch) : List ComputeStmt :=
  valueRanging d ++ (valueCutStart d ++
    [.forRangeDyn valueCuts.cutoff (.constNat 0) (.constNat 4096) (.constNat 1) (valueCutLoop d)])

theorem value_code (d : Scratch) : (stage3 d).surfaceBody=valueSelecting d++valueCutTail d := by
  rw [valueRank_split,valueCut_split]
  simp only [valueSelecting,valueRanging,List.append_assoc]

theorem value_ranks {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 1048576≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 1048576, (s.mem d.clean i.val).read .bf16=vals i) :
    ∃ t, Trace (model rest eq lt) b (valueRanging d) s t ∧
      RankReady valueRanks d t vals (computeRank eq lt vals 4096) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let setup := valueRankSetup M d s
  have ready : RankReady valueRanks d setup.val vals (computeRank eq lt vals 0) :=
    valueRank_setup_ready M d s vals read
  have next (cur : Nat) (z : State α) (_ : cur<4096)
      (ok : RankReady valueRanks d z vals (computeRank eq lt vals cur)) :
      ∃ t, run M (valueRankLoop d) (z.setReg valueRanks.other .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (valueRankLoop d) (z.setReg valueRanks.other .nat [] (fun _=>cur)) ∧
        RankReady valueRanks d t vals (computeRank eq lt vals (cur+1)) ∧ t.mem=z.mem := by
    let out := valueRankStep rest eq lt d z vals (computeRank eq lt vals cur) cur ok
    refine ⟨out.val,out.property,valueRank_step_safe rest eq lt d z vals _ cur ok b bound,?_,rfl⟩
    rw [rank_succ]
    exact valueRank_step_ready rest eq lt d z vals _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := loop_verified rest eq lt b d valueRanks (valueRankLoop d)
    vals 4096 next 0 (by decide) setup.val ready
  exact ⟨t,Trace.concat ⟨setup.property,valueRank_setup_safe M d s b bound⟩
    (Trace.rangeStmt ran safe),reg,mem⟩

theorem value_selects {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 1048576≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 1048576, (s.mem d.clean i.val).read .bf16=vals i) :
    let chosen := selectedRanks (computeRank eq lt vals 4096)
    ∃ t, Trace (model rest eq lt) b (valueSelecting d) s t ∧
      CutReady valueRanks valueCuts t chosen (computeCut chosen 4096) ∧ t.mem=s.mem := by
  let M := model rest eq lt
  let ranks := computeRank eq lt vals 4096
  let chosen := selectedRanks ranks
  obtain ⟨ranked,rankTrace,rankReady,rankMem⟩ := value_ranks rest eq lt d s b bound vals read
  let setup := valueCutSetup M d ranked vals ranks rankReady
  have ready : CutReady valueRanks valueCuts setup.val chosen (computeCut chosen 0) :=
    valueCut_setup_ready M d ranked vals ranks rankReady
  have next (cur : Nat) (z : State α) (_ : cur<4096)
      (ok : CutReady valueRanks valueCuts z chosen (computeCut chosen cur)) :
      ∃ t, run M (valueCutLoop d) (z.setReg valueCuts.cutoff .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (valueCutLoop d) (z.setReg valueCuts.cutoff .nat [] (fun _=>cur)) ∧
        CutReady valueRanks valueCuts t chosen (computeCut chosen (cur+1)) ∧ t.mem=z.mem := by
    let out := valueCutStep M d z chosen (computeCut chosen cur) cur ok
    refine ⟨out.val,out.property,valueCut_step_safe M d z chosen _ cur ok b,?_,rfl⟩
    rw [cut_succ]
    exact valueCut_step_ready M d z chosen _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := cut_loop M b valueRanks valueCuts (valueCutLoop d)
    chosen 4096 next 0 (by decide) setup.val ready
  refine ⟨t,Trace.concat rankTrace
    (Trace.concat ⟨setup.property,valueCut_setup_safe M d ranked vals ranks rankReady b⟩
      (Trace.rangeStmt ran safe)),reg,?_⟩
  exact mem.trans ((valueCut_setup_memory M d ranked vals ranks rankReady).trans rankMem)

#axiomsClean value_code
#axiomsClean value_selects
end
end VeriTile.Triton.FP.StableTopKScratch
