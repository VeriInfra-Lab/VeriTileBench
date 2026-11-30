import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.OriginalSquareAffine
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.OriginalRectangular

namespace VeriTile.Triton.FP.MuonFusedUniform.OriginalPolynomial

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window)
open CandidatePrefix (carryRead)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 17000000

private def suffix (base : String) (k : Nat) : RegionName :=
  if k = 0 then base else base ++ "_" ++ toString k

def normalized (g : Fin 3) : RegionName := suffix "vdiv" g.val

def input (g : Fin 3) (k : Fin 5) : RegionName :=
  if k.val = 0 then normalized g else suffix "vaddmm" (10*g.val+2*k.val-1)

def gram (g : Fin 3) (k : Fin 5) : RegionName := suffix "vmm" (5*g.val+k.val)

def coefficient (g : Fin 3) (k : Fin 5) : RegionName := suffix "vaddmm" (10*g.val+2*k.val)

def output (g : Fin 3) (k : Fin 5) : RegionName := suffix "vaddmm" (10*g.val+2*k.val+1)

def stem (g : Fin 3) (k : Fin 5) (offset : Nat) : String :=
  "r" ++ toString (25*g.val+6+3*k.val+offset)

def stages (g : Fin 3) (k : Fin 5) : List (List ComputeStmt) := [
  (OriginalGram.code (stem g k 0) (input g k) (gram g k) 136 136 264).surfaceBody,
  (OriginalSquareAffine.code (stem g k 1) (gram g k) (gram g k) (coefficient g k) 136 136 136).surfaceBody,
  (OriginalRectangular.code (stem g k 2) (coefficient g k) (input g k) (output g k) 136 264 136).surfaceBody]

def writes (g : Fin 3) (k : Fin 5) : List Window :=
  [(gram g k,18496), (coefficient g k,18496), (output g k,35904)]

def requiredPorts (g : Fin 3) : List Window :=
  ([0,1,2,3,4] : List (Fin 5)).flatMap fun k => (input g k,35904) :: writes g k

theorem narrow_source (g : Fin 3) (k : Fin 5) :
    stages g k = (local_muon_fused_vs_loop.StageSources.originalStages.drop (25*g.val+6+3*k.val)).take 3 := by
  fin_cases g <;> fin_cases k <;> rfl

theorem wide_source (g : Fin 3) (k : Fin 5) :
    stages g k = (local_muon_fused_vs_loop_wide.StageSources.originalStages.drop (25*g.val+6+3*k.val)).take 3 := by
  fin_cases g <;> fin_cases k <;> rfl

theorem run_step (rest : Algebra Word) (b : RegionName → Nat) (g : Fin 3) (k : Fin 5)
    (s : State Word)
    (fits : ∀ w ∈ (input g k,35904) :: writes g k, w.2 ≤ b w.1)
    (inputWords : ∀ i < 35904, s.mem (input g k) i = Cell.mk .bf16 (store16 zero16)) :
    ∃ t, Trace (model rest) b (stages g k).flatten s t ∧
      (∀ i < 35904, t.mem (output g k) i = Cell.mk .bf16 (store16 zero16)) ∧
      Frames (writes g k) s t := by
  have hInput : 35904 ≤ b (input g k) := fits (input g k,35904) (by simp)
  have hGram : 18496 ≤ b (gram g k) := fits (gram g k,18496) (by simp [writes])
  have hCoeff : 18496 ≤ b (coefficient g k) := fits (coefficient g k,18496) (by simp [writes])
  have hOutput : 35904 ≤ b (output g k) := fits (output g k,35904) (by simp [writes])
  obtain ⟨first, a, gramWords, fa⟩ := OriginalGram.run_matrix rest b (stem g k 0)
    (input g k) (gram g k) hInput hGram s zero16 inputWords (by decide +kernel)
  obtain ⟨second, c, coefWords, fc⟩ := OriginalSquareAffine.run_matrix rest b (stem g k 1)
    (gram g k) (gram g k) (coefficient g k) hGram hGram hCoeff first gramWords gramWords
  have inputRead := carryRead (fa.append fc) (r := input g k)
    (by fin_cases g <;> fin_cases k <;> decide) inputWords
  obtain ⟨third, d, values, fd⟩ := OriginalRectangular.run_matrix rest b (stem g k 2)
    (coefficient g k) (input g k) (output g k) hCoeff hInput hOutput second coefWords inputRead
  refine ⟨third, ?_, values, fa.append (fc.append fd)⟩
  simpa only [stages, List.flatten_cons, List.flatten_nil, List.append_nil] using a.concat (c.concat d)

def code (g : Fin 3) : List ComputeStmt :=
  (stages g 0).flatten ++ ((stages g 1).flatten ++ ((stages g 2).flatten ++
    ((stages g 3).flatten ++ (stages g 4).flatten)))

def windows (g : Fin 3) : List Window :=
  writes g 0 ++ (writes g 1 ++ (writes g 2 ++ (writes g 3 ++ writes g 4)))

theorem narrow_phase (g : Fin 3) :
    code g = ((local_muon_fused_vs_loop.StageSources.originalStages.drop (25*g.val+6)).take 15).flatten := by
  simp only [code,narrow_source]
  fin_cases g <;> rfl

theorem wide_phase (g : Fin 3) :
    code g = ((local_muon_fused_vs_loop_wide.StageSources.originalStages.drop (25*g.val+6)).take 15).flatten := by
  simp only [code,wide_source]
  fin_cases g <;> rfl

theorem run_phase (rest : Algebra Word) (b : RegionName → Nat) (g : Fin 3) (s : State Word)
    (fits : ∀ w ∈ requiredPorts g, w.2 ≤ b w.1)
    (inputWords : ∀ i < 35904, s.mem (normalized g) i = Cell.mk .bf16 (store16 zero16)) :
    ∃ t, Trace (model rest) b (code g) s t ∧
      (∀ i < 35904, t.mem (output g 4) i = Cell.mk .bf16 (store16 zero16)) ∧
      Frames (windows g) s t := by
  have stageFits (k : Fin 5) (w : Window) (h : w ∈ (input g k,35904) :: writes g k) :
      w.2 ≤ b w.1 :=
    fits w (List.mem_flatMap.mpr ⟨k, (by fin_cases k <;> decide), h⟩)
  obtain ⟨t0, a, w0, f0⟩ := run_step rest b g 0 s (stageFits 0) inputWords
  obtain ⟨t1, c, w1, f1⟩ := run_step rest b g 1 t0 (stageFits 1) w0
  obtain ⟨t2, d, w2, f2⟩ := run_step rest b g 2 t1 (stageFits 2) w1
  obtain ⟨t3, e, w3, f3⟩ := run_step rest b g 3 t2 (stageFits 3) w2
  obtain ⟨t4, f, w4, f4⟩ := run_step rest b g 4 t3 (stageFits 4) w3
  exact ⟨t4, a.concat (c.concat (d.concat (e.concat f))), w4, f0.append
    (f1.append (f2.append (f3.append f4)))⟩

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean narrow_phase
#axiomsClean wide_phase
#axiomsClean run_step
#axiomsClean run_phase

end
end VeriTile.Triton.FP.MuonFusedUniform.OriginalPolynomial
