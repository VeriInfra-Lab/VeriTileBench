import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBinding
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def qOld4 (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 4) : Fin 12288 :=
  ⟨b.val*6144+h.val*512+r.val*4+i.val, by have := b.isLt; have := h.isLt; have := r.isLt; have := i.isLt; omega⟩

theorem qOld4_coordinates (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 4) :
    (qOld4 b h r i).val/6144%2=b.val ∧ (qOld4 b h r i).val/512%12=h.val ∧ (qOld4 b h r i).val/4%128=r.val ∧ (qOld4 b h r i).val%4=i.val := by
  have := b.isLt; have := h.isLt; have := r.isLt; have := i.isLt
  simp only [qOld4,Fin.val_mk]
  omega

def qNew4 (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 4) : Fin 12288 :=
  ⟨r.val*96+b.val*48+h.val*4+i.val, by have := b.isLt; have := h.isLt; have := r.isLt; have := i.isLt; omega⟩

theorem qNew4_coordinates (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 4) :
    (qNew4 b h r i).val/48%2=b.val ∧ (qNew4 b h r i).val/4%12=h.val ∧ (qNew4 b h r i).val/96%128=r.val ∧ (qNew4 b h r i).val%4=i.val := by
  have := b.isLt; have := h.isLt; have := r.isLt; have := i.isLt
  simp only [qNew4,Fin.val_mk]
  omega

def Q4 (u v : RegionName) (s t : State Word) : Prop :=
  ∀ b h r i, s.mem u (qOld4 b h r i).val=t.mem v (qNew4 b h r i).val

def qOld8 (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 8) : Fin 24576 :=
  ⟨b.val*12288+h.val*1024+r.val*8+i.val, by have := b.isLt; have := h.isLt; have := r.isLt; have := i.isLt; omega⟩

theorem qOld8_coordinates (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 8) :
    (qOld8 b h r i).val/12288%2=b.val ∧ (qOld8 b h r i).val/1024%12=h.val ∧ (qOld8 b h r i).val/8%128=r.val ∧ (qOld8 b h r i).val%8=i.val := by
  have := b.isLt; have := h.isLt; have := r.isLt; have := i.isLt
  simp only [qOld8,Fin.val_mk]
  omega

def qNew8 (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 8) : Fin 24576 :=
  ⟨r.val*192+b.val*96+h.val*8+i.val, by have := b.isLt; have := h.isLt; have := r.isLt; have := i.isLt; omega⟩

theorem qNew8_coordinates (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 8) :
    (qNew8 b h r i).val/96%2=b.val ∧ (qNew8 b h r i).val/8%12=h.val ∧ (qNew8 b h r i).val/192%128=r.val ∧ (qNew8 b h r i).val%8=i.val := by
  have := b.isLt; have := h.isLt; have := r.isLt; have := i.isLt
  simp only [qNew8,Fin.val_mk]
  omega

def Q8 (u v : RegionName) (s t : State Word) : Prop :=
  ∀ b h r i, s.mem u (qOld8 b h r i).val=t.mem v (qNew8 b h r i).val

def qOld24 (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 24) : Fin 73728 :=
  ⟨b.val*36864+h.val*3072+r.val*24+i.val, by have := b.isLt; have := h.isLt; have := r.isLt; have := i.isLt; omega⟩

theorem qOld24_coordinates (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 24) :
    (qOld24 b h r i).val/36864%2=b.val ∧ (qOld24 b h r i).val/3072%12=h.val ∧ (qOld24 b h r i).val/24%128=r.val ∧ (qOld24 b h r i).val%24=i.val := by
  have := b.isLt; have := h.isLt; have := r.isLt; have := i.isLt
  simp only [qOld24,Fin.val_mk]
  omega

def qNew24 (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 24) : Fin 73728 :=
  ⟨r.val*576+b.val*288+h.val*24+i.val, by have := b.isLt; have := h.isLt; have := r.isLt; have := i.isLt; omega⟩

theorem qNew24_coordinates (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 24) :
    (qNew24 b h r i).val/288%2=b.val ∧ (qNew24 b h r i).val/24%12=h.val ∧ (qNew24 b h r i).val/576%128=r.val ∧ (qNew24 b h r i).val%24=i.val := by
  have := b.isLt; have := h.isLt; have := r.isLt; have := i.isLt
  simp only [qNew24,Fin.val_mk]
  omega

def Q24 (u v : RegionName) (s t : State Word) : Prop :=
  ∀ b h r i, s.mem u (qOld24 b h r i).val=t.mem v (qNew24 b h r i).val

def qOld64 (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 64) : Fin 196608 :=
  ⟨b.val*98304+h.val*8192+r.val*64+i.val, by have := b.isLt; have := h.isLt; have := r.isLt; have := i.isLt; omega⟩

theorem qOld64_coordinates (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 64) :
    (qOld64 b h r i).val/98304%2=b.val ∧ (qOld64 b h r i).val/8192%12=h.val ∧ (qOld64 b h r i).val/64%128=r.val ∧ (qOld64 b h r i).val%64=i.val := by
  have := b.isLt; have := h.isLt; have := r.isLt; have := i.isLt
  simp only [qOld64,Fin.val_mk]
  omega

def qNew64 (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 64) : Fin 196608 :=
  ⟨r.val*1536+b.val*768+h.val*64+i.val, by have := b.isLt; have := h.isLt; have := r.isLt; have := i.isLt; omega⟩

theorem qNew64_coordinates (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 64) :
    (qNew64 b h r i).val/768%2=b.val ∧ (qNew64 b h r i).val/64%12=h.val ∧ (qNew64 b h r i).val/1536%128=r.val ∧ (qNew64 b h r i).val%64=i.val := by
  have := b.isLt; have := h.isLt; have := r.isLt; have := i.isLt
  simp only [qNew64,Fin.val_mk]
  omega

def Q64 (u v : RegionName) (s t : State Word) : Prop :=
  ∀ b h r i, s.mem u (qOld64 b h r i).val=t.mem v (qNew64 b h r i).val

def kOld4 (b : Fin 2) (r : Fin 128) (i : Fin 4) : Fin 1024 :=
  ⟨b.val*512+r.val*4+i.val, by have := b.isLt; have := r.isLt; have := i.isLt; omega⟩

theorem kOld4_coordinates (b : Fin 2) (r : Fin 128) (i : Fin 4) :
    (kOld4 b r i).val/512%2=b.val ∧ (kOld4 b r i).val/4%128=r.val ∧ (kOld4 b r i).val%4=i.val := by
  have := b.isLt; have := r.isLt; have := i.isLt
  simp only [kOld4,Fin.val_mk]
  omega

def kNew4 (b : Fin 2) (r : Fin 128) (i : Fin 4) : Fin 1024 :=
  ⟨r.val*8+b.val*4+i.val, by have := b.isLt; have := r.isLt; have := i.isLt; omega⟩

theorem kNew4_coordinates (b : Fin 2) (r : Fin 128) (i : Fin 4) :
    (kNew4 b r i).val/4%2=b.val ∧ (kNew4 b r i).val/8%128=r.val ∧ (kNew4 b r i).val%4=i.val := by
  have := b.isLt; have := r.isLt; have := i.isLt
  simp only [kNew4,Fin.val_mk]
  omega

def K4 (u v : RegionName) (s t : State Word) : Prop :=
  ∀ b r i, s.mem u (kOld4 b r i).val=t.mem v (kNew4 b r i).val

def kOld8 (b : Fin 2) (r : Fin 128) (i : Fin 8) : Fin 2048 :=
  ⟨b.val*1024+r.val*8+i.val, by have := b.isLt; have := r.isLt; have := i.isLt; omega⟩

theorem kOld8_coordinates (b : Fin 2) (r : Fin 128) (i : Fin 8) :
    (kOld8 b r i).val/1024%2=b.val ∧ (kOld8 b r i).val/8%128=r.val ∧ (kOld8 b r i).val%8=i.val := by
  have := b.isLt; have := r.isLt; have := i.isLt
  simp only [kOld8,Fin.val_mk]
  omega

def kNew8 (b : Fin 2) (r : Fin 128) (i : Fin 8) : Fin 2048 :=
  ⟨r.val*16+b.val*8+i.val, by have := b.isLt; have := r.isLt; have := i.isLt; omega⟩

theorem kNew8_coordinates (b : Fin 2) (r : Fin 128) (i : Fin 8) :
    (kNew8 b r i).val/8%2=b.val ∧ (kNew8 b r i).val/16%128=r.val ∧ (kNew8 b r i).val%8=i.val := by
  have := b.isLt; have := r.isLt; have := i.isLt
  simp only [kNew8,Fin.val_mk]
  omega

def K8 (u v : RegionName) (s t : State Word) : Prop :=
  ∀ b r i, s.mem u (kOld8 b r i).val=t.mem v (kNew8 b r i).val

def SameInput (u : RegionName) (n : Nat) (s t : State Word) : Prop :=
  ∀ j, j<n → s.mem u j=t.mem u j

def Coefficients (u v : RegionName) (s t : State Word) : Prop :=
  ∀ (r : Fin 128) (i : Fin 4) (half : Fin 2),
    s.mem u (r.val*8+i.val)=t.mem v (r.val*8+i.val+half.val*4)

#axiomsClean qOld4_coordinates
#axiomsClean qNew4_coordinates
#axiomsClean qOld8_coordinates
#axiomsClean qNew8_coordinates
#axiomsClean qOld24_coordinates
#axiomsClean qNew24_coordinates
#axiomsClean qOld64_coordinates
#axiomsClean qNew64_coordinates
#axiomsClean kOld4_coordinates
#axiomsClean kNew4_coordinates
#axiomsClean kOld8_coordinates
#axiomsClean kNew8_coordinates

end
end VeriTile.Triton.FP.MLARotary.Forward
