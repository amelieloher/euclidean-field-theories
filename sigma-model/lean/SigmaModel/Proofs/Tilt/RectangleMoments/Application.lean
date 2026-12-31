module

public import SigmaModel.Proofs.Tilt.RectangleMoments.Setup
public import SigmaModel.Proofs.Tilt.RectangleMoments.Tests

/-! Assembly at fixed scales for TiltRectangleMoments, P2:L5335–5351. -/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.TiltRectangleMoments

open Compact Stiff Cal Tilt Gap

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules}
  {E : Reference D true} {k : Fin (s.J + 1)} [NeZero (s.sideAt true k / s.mesh)]
  {j : ℕ} {hj : j ≤ s.J} {A : Finset (Site 0 0)} {u : A × Fin s.n → ℝ}
  {h b : ℕ} {o : s.LevelSite true (Fin.last s.J)}

namespace LocalData

variable (L : LocalData E r k j hj A u o h b)

noncomputable abbrev core (_L : LocalData E r k j hj A u o h b) (i : Tile h b) := trimmed o i 2

noncomputable abbrev coreSide (_L : LocalData E r k j hj A u o h b) := b - 4 * collar b

noncomputable abbrev area (L : LocalData E r k j hj A u o h b) : ℝ :=
  Fintype.card (Tile h b) * (L.coreSide : ℝ)^2

noncomputable abbrev allCentres (L : LocalData E r k j hj A u o h b) :=
  Finset.univ.biUnion L.core

theorem core_card (hbR : b ≤ s.sideAt true s.J) (i : Tile h b) :
    (L.core i).card = L.coreSide^2 := by
  simpa using trimmed_card o i 2 hbR

theorem cores_disjoint (hb : 0 < b) (hR : 2*h ≤ s.sideAt true s.J)
    {i i' : Tile h b} (hi : i ≠ i') : Disjoint (L.core i) (L.core i') := by
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  have hs := trimmed_dist o hR hi hx hx'
  have hc : 0 < collar b := by
    exact_mod_cast (Real.sqrt_pos.mpr (show (0 : ℝ) < b by exact_mod_cast hb)).trans_le
      (sqrt_le_collar b)
  simp only [siteDist, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, add_zero] at hs
  omega

theorem allCentres_card (hb : 0 < b) (hfit : b ≤ h) (hR : 2*h ≤ s.sideAt true s.J) :
    (L.allCentres.card : ℝ) = L.area := by
  rw [Finset.card_biUnion (fun i _ i' _ hi => L.cores_disjoint hb hR hi)]
  simp [L.core_card (by omega : b ≤ s.sideAt true s.J), Finset.sum_const]

theorem area_pos (hb : 100 ≤ b) (hfit : b ≤ h) : 0 < L.area := by
  have ht : (0 : ℝ) < Fintype.card (Tile h b) := by
    exact_mod_cast tile_card_pos (by omega : 0 < b) hfit
  have hc : 0 < L.coreSide := by
    have := twice_core_side_le hb
    change 0 < b - 4 * collar b
    omega
  exact mul_pos ht (pow_pos (by exact_mod_cast hc) _)

theorem sum_cores_le {f : Tile h b → s.LevelSite true (Fin.last s.J) → ℝ}
    {d : ℝ} (hbR : b ≤ s.sideAt true s.J)
    (hbound : ∀ i, ∑ x ∈ L.core i, f i x ≤ d * (L.core i).card) :
    ∑ i : Tile h b, ∑ x ∈ L.core i, f i x ≤ d * L.area := by
  refine (Finset.sum_le_sum fun i _ => hbound i).trans_eq ?_
  simp only [L.core_card hbR, Nat.cast_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

structure StatisticalBounds (L : LocalData E r k j hj A u o h b)
    (m : ℕ) (C ε η : ℝ) : Prop where
  posterior : ∀ a ≤ 2*m+2, ∀ B : Finset (s.LevelSite true (Fin.last s.J)), L.coreSide^2 ≤ B.card →
    ∀ S : Measure (Run s true), IsProbabilityMeasure S → S ≪ E.P →
    klDiv S E.P ≤ ENNReal.ofReal (η * B.card) →
    ∑ x ∈ B, |L.rawMean S x a - L.runMean (E.T0 S) x a| ≤ ε * B.card
  lower : ∀ a < m, ∀ i, ∀ S : Measure (Run s true), IsProbabilityMeasure S → S ≪ E.P →
    klDiv S E.P ≤ ENNReal.ofReal (η * (L.coreSide : ℝ)^2) →
    ∑ x ∈ L.core i, |L.runMean (E.T0 S) x a - L.runMean E.P x a| ≤ ε * (L.core i).card
  higher : ∀ S : Measure (Run s true), IsProbabilityMeasure S → S ≪ E.P →
    ∀ x, L.runMean (E.T0 S) x (2*m+2) ≤ C
  localization : ∀ a ≤ 2*m+2, a * L.bound ^ (a - 1) * L.local_error ≤ ε

theorem reference_moments {m : ℕ} {C ε η : ℝ} (hη : 0 ≤ η)
    (stats : L.StatisticalBounds m C ε η) (hbR : b ≤ s.sideAt true s.J)
    (fixed : VArray s true k)
    (hdom : ∀ i w, (L.fiber fixed i w).map (L.region i).restrict ≤
      ENNReal.ofReal (Real.exp (η * (L.coreSide : ℝ)^2)) • L.law.law.map (L.region i).restrict) :
    (∀ w, ∀ a < m, ∑ i : Tile h b, ∑ x ∈ L.core i,
      |L.fiberMean fixed i x a w - L.runMean E.P x a| ≤ (3 * ε) * L.area) ∧
    (∀ w, ∑ i : Tile h b, ∑ x ∈ L.core i,
      L.fiberMean fixed i x (2*m+2) w ≤ (C + 2 * ε) * L.area) := by
  have gap (w) (i : Tile h b) :
      ∃ S : Measure (Run s true), IsProbabilityMeasure S ∧ S ≪ E.P ∧
        klDiv S E.P ≤ ENNReal.ofReal (η * (L.coreSide : ℝ)^2) ∧
        ∀ a ≤ 2*m+2,
          ∑ x ∈ L.core i, |L.fiberMean fixed i x a w - L.runMean (E.T0 S) x a| ≤
            (2 * ε) * (L.core i).card := by
    obtain ⟨S, hS, hSP, hKL, hLift⟩ := L.local_run fixed i w (by positivity) (hdom i w)
    refine ⟨S, hS, hSP, hKL, fun a ha => ?_⟩
    exact L.local_fiber_gap fixed i w a S (stats.localization a ha) (fun x => hLift x a)
      (stats.posterior a ha (L.core i) (L.core_card hbR i).ge S hS hSP (by
        simpa only [L.core_card hbR i, Nat.cast_pow] using hKL))
  constructor
  · intro w a ha
    refine L.sum_cores_le hbR fun i => ?_
    obtain ⟨S, hS, hSP, hKL, hgap⟩ := gap w i
    exact L.lower_fiber_sum fixed i w a S (hgap a (by omega)) (stats.lower a ha i S hS hSP hKL)
  · intro w
    refine L.sum_cores_le hbR fun i => ?_
    obtain ⟨S, hS, hSP, -, hgap⟩ := gap w i
    exact L.higher_fiber_sum fixed i w _ S (hgap _ le_rfl) (stats.higher S hS hSP)

theorem tilted_moments {m : ℕ} {C ε η γ : ℝ} (hγ : 0 ≤ γ)
    (stats : L.StatisticalBounds m C ε η) (hb : 100 ≤ b) (hfit : b ≤ h)
    (hR : 2*h ≤ s.sideAt true s.J) (T : Measure (Run s true)) [IsProbabilityMeasure T]
    (hT : T ≪ E.P) (hEnt : klDiv T E.P ≤ ENNReal.ofReal (η * L.area))
    (hEntRect : klDiv T E.P ≤ ENNReal.ofReal (Fintype.card (Tile h b) * γ))
    (hsmall : 2 * L.bound ^ m * Real.sqrt γ ≤ ε) (fixed : VArray s true k)
    (hdom : ∀ w : VArray s true k,
      let read : VArray s true k → ∀ i, L.region i → Vertex s.n :=
        fun z i => (L.region i).restrict z
      (L.law.given L.exterior w).map read ≤
        ENNReal.ofReal (Real.exp (Fintype.card (Tile h b) * γ)) •
          Measure.pi (fun i => (L.fiber fixed i w).map (L.region i).restrict)) :
    ∑ i : Tile h b, ∑ x ∈ L.core i,
      |(∫ w, L.fiberMean fixed i x m w ∂(E.T0 T).map (Run.ωApp k)) -
        L.runMean (E.T0 T) x m| ≤ (3 * ε) * L.area := by
  classical
  let S := E.T0 T
  have : IsProbabilityMeasure E.P := L.valid.2.2.2.1.1
  have hproj := CalTiltProjection.proof r s hs D E L.valid T inferInstance hT k
  have hS : IsProbabilityMeasure S := hproj.1
  have hSP : S ≪ E.P := hproj.2.2.1
  have hSkl : klDiv S E.P ≤ klDiv T E.P := hproj.2.2.2.2.2.2.2.1
  have hcard : (L.allCentres.card : ℝ) = L.area := L.allCentres_card (by omega) hfit hR
  have hcsmall : L.coreSide^2 ≤ L.allCentres.card := by
    have hN := tile_card_pos (by omega : 0 < b) hfit
    have hcast : (1 : ℝ) ≤ Fintype.card (Tile h b) := by exact_mod_cast hN
    exact_mod_cast (le_mul_of_one_le_left (sq_nonneg (L.coreSide : ℝ)) hcast).trans_eq hcard.symm
  have hcomp := stats.posterior m (by omega) L.allCentres hcsmall S hS hSP
    (hSkl.trans (by rw [hcard]; exact hEnt))
  have hT0 : E.T0 S = S := t0_idempotent L.valid T hT
  rw [hT0, hcard, Finset.sum_biUnion (fun i _ i' _ hne =>
    L.cores_disjoint (by omega) hR hne)] at hcomp
  let ζ := S.map (Run.ωApp k)
  have hm := measurable_omegaApp (s := s) k
  have : IsProbabilityMeasure ζ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hS
  have hξ : klDiv ζ L.law.law ≤ ENNReal.ofReal (Fintype.card (Tile h b) * γ) := by
    rw [← L.map_law]
    exact (klDiv_map_le S E.P hm).trans (hSkl.trans hEntRect)
  obtain ⟨d, -, hd, hdtest⟩ := L.compare_fibers fixed ζ (by positivity) (by positivity) hξ m hdom
  have hN := tile_card_pos (by omega : 0 < b) hfit
  have hM : (0 : ℝ) < Fintype.card (Tile h b) := by exact_mod_cast hN
  have hev : (∑ i, d i) / Fintype.card (Tile h b) ≤ Real.sqrt γ := by
    exact (mean_le_sqrt_of_sum_sq d (e := 2 * γ) (by linarith) hN).trans_eq (by ring_nf)
  have havg := mul_le_mul_of_nonneg_left ((div_le_iff₀ hM).mp hev)
    (show 0 ≤ 2 * L.bound ^ m by positivity [L.bound_one])
  have havg' : 2 * L.bound ^ m * (∑ i, d i) ≤ ε * (Fintype.card (Tile h b) : ℝ) := by
    exact havg.trans ((by ring : 2 * L.bound ^ m * (Real.sqrt γ * _) =
      (2 * L.bound ^ m * Real.sqrt γ) * _).le.trans (mul_le_mul_of_nonneg_right hsmall hM.le))
  exact L.tilted_fiber_sum fixed m S (stats.localization m (by omega)) d hdtest (by omega)
    hcomp havg'

theorem normalize_moments {m : ℕ} {C e η γ δ : ℝ} (he : 0 ≤ e) (heδ : 3 * e ≤ δ)
    (hη : 0 ≤ η) (hγ : 0 ≤ γ) (stats : L.StatisticalBounds m C e η)
    (hb : 100 ≤ b) (hfit : b ≤ h) (hR : 2*h ≤ s.sideAt true s.J)
    (T : Measure (Run s true)) [IsProbabilityMeasure T]
    (hEnt : klDiv T E.P ≤ ENNReal.ofReal
      (min (η / 16) (γ / (4 * (b : ℝ)^2)) * (h : ℝ)^2))
    (hsmall : 2 * L.bound ^ m * Real.sqrt γ ≤ e)
    (fixed : VArray s true k) {CE cE : ℝ} (hCE : 0 < CE) (hcE : 0 < cE)
    (hinc : L.law.increments CE cE)
    (hca : ∀ i, interaction CE cE (L.region i) (Finset.univ \ L.region i) ≤
      η * (L.coreSide : ℝ)^2)
    (hcb : ∀ i,
      interaction CE cE (L.region i) (Finset.univ.biUnion L.region \ L.region i) ≤ γ) :
    let ζ := (E.T0 T).map (Run.ωApp k)
    (∀ i x a, Measurable (L.fiberMean fixed i x a)) ∧
    (∀ w a, 1 ≤ a → a < m →
      (∑ i : Tile h b, ∑ x ∈ L.core i,
        |L.fiberMean fixed i x a w - L.runMean E.P x a|) / L.area ≤ δ) ∧
    (∀ w, (∑ i : Tile h b, ∑ x ∈ L.core i, L.fiberMean fixed i x (2*m+2) w) /
      L.area ≤ C + δ) ∧
    (∑ i : Tile h b, ∑ x ∈ L.core i,
      |(∫ w, L.fiberMean fixed i x m w ∂ζ) - L.runMean (E.T0 T) x m|) / L.area ≤ δ := by
  classical
  have harea := L.area_pos hb hfit
  have : IsProbabilityMeasure E.P := L.valid.2.2.2.1.1
  have hTac : T ≪ E.P := (klDiv_ne_top_iff.mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEnt)).1
  have hEnt' : klDiv T E.P ≤ ENNReal.ofReal (η * L.area) := hEnt.trans
    (ENNReal.ofReal_le_ofReal (by
      calc
        _ ≤ (η / 16) * (h : ℝ)^2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        _ ≤ _ := by
          have hg := square_le_sixteen_core_area hb hfit
          exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ η / 16)).trans_eq (by ring)))
  have hEntRect : klDiv T E.P ≤ ENNReal.ofReal (Fintype.card (Tile h b) * γ) := hEnt.trans
    (ENNReal.ofReal_le_ofReal (by
      have hbb : 0 < 4 * (b : ℝ)^2 := by positivity
      calc
        _ ≤ (γ / (4 * (b : ℝ)^2)) * (h : ℝ)^2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
        _ ≤ _ := by
          have hg := square_le_four_tile_area (by omega : 0 < b) hfit
          refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq ?_
          field_simp))
  have hdom := L.dominations (cb := Fintype.card (Tile h b) * γ) hCE hcE hinc
    (fun _ _ hne => vertexRectangle_disjoint hs k o (by omega) hR hne) hca
    (by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun i _ => hcb i) fixed
  obtain ⟨hlo, hhi⟩ := L.reference_moments hη stats (by omega) fixed hdom.1
  have hT' := L.tilted_moments hγ stats hb hfit hR T hTac hEnt' hEntRect hsmall fixed hdom.2
  exact ⟨L.measurable_fiber fixed,
    fun w d _ hd => ((div_le_iff₀ harea).mpr (hlo w d hd)).trans heδ,
    fun w => ((div_le_iff₀ harea).mpr (hhi w)).trans (by linarith),
    ((div_le_iff₀ harea).mpr hT').trans heδ⟩

end LocalData
end SigmaModel.TiltRectangleMoments
