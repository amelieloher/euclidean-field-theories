module

public import SigmaModel.Defs.Exp.Step

/-!
# Reindexing energy data for WeightTranslation (L1204–L1224, L1752)
The finite energy expressions commute with bijections of all their index types.
-/

public section

namespace SigmaModel.ExpTranslation

open scoped Classical

variable {I J Y H I' J' Y' H' : Type}
  [Fintype I] [Fintype J] [Fintype Y] [Fintype H]
  [Fintype I'] [Fintype J'] [Fintype Y'] [Fintype H'] {n : ℕ}

/-- Pull back the energy data by bijections of its four index types. -/
@[expose] def reindexEnergy (D : EnergyData I' J' Y' H' n)
    (e : I ≃ I') (f : J ≃ J') (g : Y ≃ Y') (h : H ≃ H') :
    EnergyData I J Y H n where
  c₀ := D.c₀
  d := D.d
  u := D.u
  u' := D.u'
  root i j := D.root (e i) (e j)
  root' i j := D.root' (f i) (f j)
  isoM r s := D.isoM (((Equiv.refl (Fin 2)).prodCongr e).sumCongr g r)
    (((Equiv.refl (Fin 2)).prodCongr f) s)
  isoN r s := D.isoN (h r) (((Equiv.refl (Fin 2)).prodCongr f) s)
  mask i := D.mask (e i)
  mask' j := D.mask' (f j)
  clip := D.clip
  grad i := D.grad (e i)
  grad' j := D.grad' (f j)
  obs y := D.obs (g y)

variable (D : EnergyData I' J' Y' H' n)
  (e : I ≃ I') (f : J ≃ J') (g : Y ≃ Y') (h : H ≃ H')

local notation "E" => reindexEnergy D e f g h
local notation "er" => Equiv.prodCongr (Equiv.refl (Fin 2)) e
local notation "fr" => Equiv.prodCongr (Equiv.refl (Fin 2)) f
local notation "gr" => Equiv.sumCongr er g

omit [Fintype J] [Fintype Y] [Fintype H] [Fintype J'] [Fintype Y'] [Fintype H'] in
@[simp] theorem energyX_reindex (i : Fin 2 × I) :
    (E).X i = D.X (er i) := by
  unfold EnergyData.X
  rw [← e.sum_comp]
  rfl

omit [Fintype I] [Fintype Y] [Fintype H] [Fintype I'] [Fintype Y'] [Fintype H'] in
@[simp] theorem energyX'_reindex (i : Fin 2 × J) :
    (E).X' i = D.X' (fr i) := by
  unfold EnergyData.X'
  rw [← f.sum_comp]
  rfl

omit [Fintype I] [Fintype J] [Fintype Y] [Fintype H]
  [Fintype I'] [Fintype J'] [Fintype Y'] [Fintype H'] in
@[simp] theorem energyLong_reindex (i : J) : (E).Long i ↔ D.Long (f i) := Iff.rfl

omit [Fintype I] [Fintype Y] [Fintype H] [Fintype I'] [Fintype Y'] [Fintype H'] in
@[simp] theorem energyζ_reindex (i : Fin 2 × J) :
    (E).ζ i = D.ζ (fr i) := by
  simp only [EnergyData.ζ, energyX'_reindex, energyLong_reindex]
  rfl

omit [Fintype I] [Fintype Y] [Fintype H] [Fintype I'] [Fintype Y'] [Fintype H'] in
@[simp] theorem energyzw_reindex (i : (Fin 2 × I) ⊕ Y) :
    (E).zw i = D.zw (gr i) := by
  unfold EnergyData.zw
  rw [← (fr).sum_comp]
  simp only [energyζ_reindex]
  rfl

omit [Fintype I] [Fintype Y] [Fintype H] [Fintype I'] [Fintype Y'] [Fintype H'] in
@[simp] theorem energyNζ_reindex (i : H) :
    (E).Nζ i = D.Nζ (h i) := by
  unfold EnergyData.Nζ
  rw [← (fr).sum_comp]
  simp only [energyζ_reindex]
  rfl

omit [Fintype Y] [Fintype H] [Fintype Y'] [Fintype H'] in
@[simp] theorem energyF_reindex (i : I) :
    (E).F i = D.F (e i) := by
  simp only [EnergyData.F, energyX_reindex, energyzw_reindex]
  rfl

omit [Fintype I] [Fintype Y] [Fintype H] [Fintype I'] [Fintype Y'] [Fintype H'] in
@[simp] theorem energyB_reindex (i : Y) :
    (E).B i = D.B (g i) := by
  simp only [EnergyData.B, energyzw_reindex]
  rfl

omit [Fintype I] [Fintype J] [Fintype Y] [Fintype H]
  [Fintype I'] [Fintype J'] [Fintype Y'] [Fintype H'] in
@[simp] theorem energyC_reindex (i : J) :
    (E).C i = D.C (f i) := by
  simp only [EnergyData.C, energyLong_reindex]
  rfl

omit [Fintype I] [Fintype Y] [Fintype H] [Fintype I'] [Fintype Y'] [Fintype H'] in
@[simp] theorem energyN_reindex (i : H) :
    (E).N i = D.N (h i) := by
  simp [EnergyData.N]

omit [Fintype H] [Fintype H'] in
@[simp] theorem energyU_reindex (i : J) :
    (E).U i = D.U (f i) := by
  unfold EnergyData.U
  apply Finset.sum_congr rfl
  intro j _
  rw [← (er).sum_comp, ← g.sum_comp]
  simp only [energyζ_reindex, energyX_reindex, energyX'_reindex]
  rfl

@[simp] theorem energyZ_reindex (i : J) :
    (E).Z i = D.Z (f i) := by
  unfold EnergyData.Z
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← (gr).sum_comp, ← h.sum_comp]
  simp only [energyζ_reindex, energyzw_reindex, energyNζ_reindex]
  rfl

end SigmaModel.ExpTranslation


