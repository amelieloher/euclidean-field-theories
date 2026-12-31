module

public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Proofs.S12.Exist.Variational
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The momentum sector and its intersection with the orthogonal complement of
the wave are closed. This gives the sector form resolvent at paper line 4304. -/

public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

namespace Phi44.Proofs.S12Exist

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ}

theorem shift_preserves_volume (a : TorusSite N) :
    MeasurePreserving (torusShiftField a) volume volume := by
  convert volume_measurePreserving_piCongrLeft (fun _ : TorusSite N => ℝ) (Equiv.addRight a) using 1
  funext φ x
  let e := Equiv.addRight a
  have he := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e φ (e.symm x)
  rw [e.apply_symm_apply] at he
  simpa [e, torusShiftField, sub_eq_add_neg] using he.symm

theorem ae_shift (hd : HasGibbsDensity H) (a : TorusSite N) {P : TorusField N → Prop}
    (h : ∀ᵐ φ ∂gibbsLaw H, P φ) : ∀ᵐ φ ∂gibbsLaw H, P (torusShiftField a φ) := by
  have hv : ∀ᵐ φ ∂(volume : Measure (TorusField N)), P φ :=
    (absolutelyContinuous_tilted hd.1).ae_le h
  exact (tilted_absolutelyContinuous _ _).ae_le ((shift_preserves_volume a).quasiMeasurePreserving.ae hv)

theorem inSector_congr (hd : HasGibbsDensity H) {k : TorusSite N} {f g : TorusField N → ℂ}
    (he : f =ᵐ[gibbsLaw H] g) : InSector (gibbsLaw H) k f ↔ InSector (gibbsLaw H) k g := by
  have h {f g : TorusField N → ℂ} (e : f =ᵐ[gibbsLaw H] g)
      (hf : InSector (gibbsLaw H) k f) : InSector (gibbsLaw H) k g := by
    intro a
    filter_upwards [hf a, e, ae_shift hd a e] with φ hφ h₀ h₁
    exact h₁.symm.trans (hφ.trans (congrArg (_ * ·) h₀))
  exact ⟨h he, h he.symm⟩

/-- The subspace represented by the functions with the prescribed shift phase. -/
noncomputable def sector (hd : HasGibbsDensity H) (k : TorusSite N) :
    Submodule ℂ (ScalarL2 (gibbsLaw H)) where
  carrier := {u | InSector (gibbsLaw H) k (⇑u)}
  zero_mem' := by
    apply (inSector_congr hd (Lp.coeFn_zero ℂ 2 (gibbsLaw H))).mpr
    intro a
    exact ae_of_all _ fun _ => (mul_zero _).symm
  add_mem' {u v} hu hv := by
    apply (inSector_congr hd (Lp.coeFn_add u v)).mpr
    intro a
    filter_upwards [hu a, hv a] with φ h₁ h₂
    exact (congrArg₂ (· + ·) h₁ h₂).trans (mul_add _ _ _).symm
  smul_mem' c u hu := by
    apply (inSector_congr hd (Lp.coeFn_smul c u)).mpr
    intro a
    filter_upwards [hu a] with φ hφ
    change c * u (torusShiftField a φ) = _ * (c * u φ)
    rw [hφ, mul_left_comm]

theorem mem_sector (hd : HasGibbsDensity H) (k : TorusSite N)
    (u : ScalarL2 (gibbsLaw H)) :
    u ∈ sector hd k ↔ InSector (gibbsLaw H) k (⇑u) := Iff.rfl

theorem sector_isClosed (hd : HasGibbsDensity H) (k : TorusSite N) :
    IsClosed (sector hd k : Set (ScalarL2 (gibbsLaw H))) := by
  apply isSeqClosed_iff_isClosed.mp
  intro u v hu huv
  rw [SetLike.mem_coe, mem_sector]
  obtain ⟨ns, _, ht⟩ := (tendstoInMeasure_of_tendsto_Lp huv).exists_seq_tendsto_ae
  intro a
  have he (n : ℕ) := (mem_sector hd k (u (ns n))).mp (hu (ns n)) a
  filter_upwards [ht, ae_shift hd a ht, ae_all_iff.mpr he] with φ htφ htaφ heφ
  exact tendsto_nhds_unique htaφ ((tendsto_const_nhds.mul htφ).congr (fun n => (heφ n).symm))

private noncomputable def perp (hd : HasGibbsDensity H) {k : TorusSite N}
    (hk : MemLp (wave k) 2 (gibbsLaw H)) : Submodule ℂ (ScalarL2 (gibbsLaw H)) :=
  sector hd k ⊓ (innerSL ℂ (hk.toLp (wave k))).ker

private theorem perp_isClosed (hd : HasGibbsDensity H) {k : TorusSite N}
    (hk : MemLp (wave k) 2 (gibbsLaw H)) :
    IsClosed (perp hd hk : Set (ScalarL2 (gibbsLaw H))) :=
  (sector_isClosed hd k).inter (ContinuousLinearMap.isClosed_ker _)

private theorem mem_perp_iff (hd : HasGibbsDensity H) {k : TorusSite N}
    (hk : MemLp (wave k) 2 (gibbsLaw H)) {f : TorusField N → ℂ}
    (hf : MemLp f 2 (gibbsLaw H)) :
    hf.toLp f ∈ perp hd hk ↔ f ∈ sectorPerp (gibbsLaw H) k := by
  change (hf.toLp f ∈ sector hd k ∧ ⟪hk.toLp (wave k), hf.toLp f⟫_ℂ = 0) ↔ _
  rw [mem_sector, inSector_congr hd hf.coeFn_toLp, ← l2Inner_toLp hk hf]
  exact ⟨fun h => ⟨hk, hf, h.1, h.2⟩, fun h => h.2.2⟩

theorem _root_.Phi44.Proofs.formResolventExistsUnique : FormResolvent.ExistsUnique.Stmt := by
  intro N _ H hH hd k hk s hs z hz
  obtain ⟨f, G, hf, hfS, he, hu⟩ := solveForm hH hd (perp hd hk) (perp_isClosed hd hk) hs hz
  refine ⟨⟨f, G, hz, (mem_perp_iff hd hk hf.1).mp hfS, hf, ?_⟩, ?_⟩
  · intro h K hhS hh
    exact he h K hh ((mem_perp_iff hd hk hh.1).mpr hhS)
  · intro a b A B ha hb
    have unique (v : TorusField N → ℂ) (V : TorusField N → TorusSite N → ℂ)
        (hv : IsFormResolvent (gibbsLaw H) (sectorPerp (gibbsLaw H) k) s z v V) :
        f =ᵐ[gibbsLaw H] v ∧ ∀ i, (fun φ => G φ i) =ᵐ[gibbsLaw H] fun φ => V φ i :=
      hu v V hv.2.2.1 ((mem_perp_iff hd hk hv.2.2.1.1).mpr hv.2.1)
        (fun h K hh hhS => hv.2.2.2 h K ((mem_perp_iff hd hk hh.1).mp hhS) hh)
    exact ⟨(unique a A ha).1.symm.trans (unique b B hb).1,
      fun i => ((unique a A ha).2 i).symm.trans ((unique b B hb).2 i)⟩

end Phi44.Proofs.S12Exist
