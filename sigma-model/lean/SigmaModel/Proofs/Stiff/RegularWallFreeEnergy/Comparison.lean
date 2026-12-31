module

public import SigmaModel.Proofs.Stiff.RegularWallFreeEnergy.Coupling
public import SigmaModel.Proofs.Stiff.RegularWallFreeEnergy.Decay
public import SigmaModel.Proofs.Stiff.RegularWallFreeEnergy.Cumulants
import SigmaModel.Proofs.Stiff.RegularFreeEnergy.Limit
import SigmaModel.Proofs.Stiff.RegularSize.BasisJets
import SigmaModel.Proofs.Stiff.RegularJetEstimate.PerData
import SigmaModel.Proofs.Euclid.TreeSums.Geometry

/-! # The free energy difference at a fixed field, P2:L2670–2677. -/

public section

namespace SigmaModel.RegularWallFreeEnergy

open MeasureTheory Compact Stiff GaussianFreeEnergy
open scoped ENNReal NNReal

noncomputable section

variable {g : Grid} {d : ℕ}

local notation "Z" => (EuclidCoords g.X d)
local notation "K" => (g.Y × Fin (d+1))

private theorem moment_seven {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {A : ℝ}
    (h : MemLp f 14 μ ∧ euclidLp μ 14 f ≤ A) :
    MemLp f 7 μ ∧ euclidLp μ 7 f ≤ A :=
  ⟨h.1.mono_exponent (by norm_num), (euclidLp_mono' (by norm_num) h.1).trans h.2⟩

private theorem coupled_pure_jets {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {E : Frame d g.X} {N : ℕ} {γ : ℝ} (F : Families D V E N γ)
    {A r Q S H c B cw : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hQ : 0 ≤ Q) (hH : 0 ≤ H)
    (hB : 0 ≤ B) (hb : 0 ≤ D.b) (hcw : 0 ≤ cw)
    (hreg : RegularJetBounds D V E A r) (hwall : WallJetBounds D V E N 14 B cw r)
    (hw₀ : WeightMoments (g := g) (d := d) (euclidLaw D.b (D.W V E)) 14 r Q)
    (hw₁ : WeightMoments (g := g) (d := d) (euclidLaw D.b (D.WM V E N)) 14 r Q)
    {ν : Measure (Z × Z)} [IsProbabilityMeasure ν]
    (hν : Bg.IsCoupling (euclidLaw D.b (D.W V E)) (euclidLaw D.b (D.WM V E N)) ν)
    (hmass : ∀ Y : g.Y, ∑ x : g.X, Real.exp (-r * siteDist Y (g.index x)) ≤ S)
    (hdist : ∀ x : g.X, MemLp (fun z => euclidSite (z.2-z.1) x) 28 ν ∧
      euclidLp ν 28 (fun z => euclidSite (z.2-z.1) x) ≤ H * Real.exp (-c*D.b))
    (J : List K) (hJ : 1 ≤ J.length) (hk : J.length ≤ 7) :
    let f := euclidJet (D.ambientFamily V E none) J [] (fieldCoord V)
    let h := euclidJet (D.ambientFamily V E (some N)) J [] (fieldCoord V)
    MemLp f 7 (euclidLaw D.b (D.W V E)) ∧ MemLp h 7 (euclidLaw D.b (D.WM V E N)) ∧
      euclidLp (euclidLaw D.b (D.W V E)) 7 f ≤ A*Q+B ∧
      euclidLp (euclidLaw D.b (D.WM V E N)) 7 h ≤ A*Q+B ∧
      MemLp (fun z => h z.2 - f z.1) 7 ν ∧
      euclidLp ν 7 (fun z => h z.2 - f z.1) ≤
        (4*A*Q*d*S*H+B) * Real.exp (-(min c cw)*D.b) := by
  let _ := CompactMinimumTools.siteMetric g.coarse
  let _ := hw₀.probability
  let _ := hw₁.probability
  let f₀ := euclidJet (D.ambientFamily V E none) J [] (fieldCoord V)
  let f₁ := euclidJet (D.ambientFamily V E (some N)) J [] (fieldCoord V)
  let δ := f₁ - f₀
  have hJ' : 0 < J.length + ([] : List (EuclidCoord g.X d)).length := by
    simpa using (show 0 < J.length from hJ)
  have hk' : J.length + ([] : List (EuclidCoord g.X d)).length ≤ 8 := by
    simpa using hk.trans (by decide : 7 ≤ 8)
  have hD : 0 ≤ r * euclidDiameter (jetBlocks J ([] : List (EuclidCoord g.X d))) :=
    mul_nonneg hr (EuclidTreeSums.diameter_nonneg _)
  have hexp : Real.exp (-r * euclidDiameter (jetBlocks J ([] : List (EuclidCoord g.X d)))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr hD)
  obtain ⟨hf, hfB⟩ := moment_seven
    (regular_jet_moment F.regular.1 (F.base_mem none) hA hw₀ hreg J [] hJ' hk')
  obtain ⟨hg, hgB⟩ := moment_seven
    (modified_jet_moment F (by norm_num) hA hB (mul_nonneg hcw hb) hw₁ hreg hwall J [] hJ' hk')
  have hfg := regular_jet_coupled_difference (p := 14) (e := H * Real.exp (-c*D.b))
    (by norm_num) hA hr hQ (by positivity)
    F.regular.1 (F.base_mem none) hreg hν hw₀ hw₁ hmass
      (fun x => by simpa only [show (2 : ℝ≥0)*14 = 28 by norm_num, ENNReal.coe_ofNat]
        using hdist x) J hJ hk
  obtain ⟨hd, hdB⟩ := wall_jet_bound F hwall J [] hJ' hk'
  obtain ⟨hd', hdB'⟩ := moment_comp_measurePreserving ⟨measurable_snd, hν.2⟩ hd
  have heq : (fun z => (δ ∘ Prod.snd) z + (f₀ z.2 - f₀ z.1)) =
      fun z => f₁ z.2 - f₀ z.1 := by
    funext z
    change (f₁ z.2 - f₀ z.2) + (f₀ z.2 - f₀ z.1) = _
    ring
  have hdif : MemLp (fun z => f₁ z.2 - f₀ z.1) 14 ν ∧
      euclidLp ν 14 (fun z => f₁ z.2 - f₀ z.1) ≤
        (4*A*Q*d*S*H+B) * Real.exp (-(min c cw)*D.b) := by
    rw [← heq]
    refine ⟨hd'.add hfg.1, (euclidLp_add_le' (by norm_num) hd' hfg.1).trans ?_⟩
    rw [hdB']
    have hS : 0 ≤ S := by
      obtain ⟨k, _, rfl⟩ := List.exists_cons_of_ne_nil (l := J) (by rintro rfl; simp at hJ)
      exact (Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _)).trans (hmass k.1)
    have hmin₀ := mul_le_mul_of_nonneg_right (min_le_left c cw) hb
    have hmin₁ := mul_le_mul_of_nonneg_right (min_le_right c cw) hb
    rw [add_mul]
    refine (add_le_add hdB hfg.2).trans ?_
    calc
      _ ≤ B * Real.exp (-(min c cw)*D.b) + (4*A*Q*d*S*H) * Real.exp (-(min c cw)*D.b) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hB
        · rw [mul_assoc (4*A*Q*d*S) H]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hH) (by positivity)
      _ = _ := add_comm _ _
  exact ⟨hf, hg, (hfB.trans (mul_le_of_le_one_right (by positivity) hexp)).trans
    (le_add_of_nonneg_right hB), hgB.trans (mul_le_of_le_one_right (by positivity) hexp),
    moment_seven hdif⟩

/-- The comparison combines the Boltzmann-strength bound from cumulants and the
spatial bound from response trees. The change of basis costs at most (d+1)^7. -/
theorem comparison_constant {γ ar Br r A B Q S H c cw : ℝ}
    (hγ : 0 < γ) (har : 0 < ar) (hBr : 0 ≤ Br) (hr : 0 < r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hS : 0 ≤ S) (hH : 0 ≤ H)
    (hc : 0 < c) (hcw : 0 < cw) (d L : ℕ) (hL : 0 < L) :
    ∃ C > 0, ∀ (g : Grid), g.Legal → g.L = L →
    ∀ (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X) (N : ℕ),
    Stiff.IsFrame (D.pred V) E → 1 ≤ D.b →
    Families D V E N (γ / (L : ℝ)^2) →
    ConditionalRange ar Br (D.W V E) → ConditionalRange ar Br (D.WM V E N) →
    RegularJetBounds D V E A r → WallJetBounds D V E N 14 B cw r →
    WeightMoments (g := g) (d := d) (euclidLaw D.b (D.W V E)) 14 r Q →
    WeightMoments (g := g) (d := d) (euclidLaw D.b (D.WM V E N)) 14 r Q →
    (∀ Y : g.Y, ∑ x : g.X, Real.exp (-r * siteDist Y (g.index x)) ≤ S) →
    ∀ (ν : Measure (EuclidCoords g.X d × EuclidCoords g.X d)), IsProbabilityMeasure ν →
    Bg.IsCoupling (euclidLaw D.b (D.W V E)) (euclidLaw D.b (D.WM V E N)) ν →
    (∀ x : g.X, MemLp (fun z => euclidSite (z.2-z.1) x) 28 ν ∧
      euclidLp ν 28 (fun z => euclidSite (z.2-z.1) x) ≤ H * Real.exp (-c*D.b)) →
    ∀ {m : ℕ}, 1 ≤ m → m ≤ 7 → ∀ (I : Fin m → g.Y) (v : Fin m → Amb (d+1)),
    (∀ i, ‖v i‖ ≤ 1) →
      |jet (D.logIntegral V E (some N)) V I v - jet (D.logIntegral V E none) V I v| ≤
        C * Real.exp (-(min c cw / 4)*D.b - (responseRate γ ar Br r / 2)*diameter I) := by
  let M := A*Q+B
  let ε := 4*A*Q*d*S*H+B
  obtain ⟨C₁, hC₁, h₁⟩ := free_energy_cumulant_compare 7 (A := M) (E := ε)
    (by positivity) (by positivity) (lt_min hc hcw)
  obtain ⟨C₂, hC₂, h₂⟩ := free_energy_decay hγ har hBr hr (A := M) (by positivity) d L hL
  refine ⟨((d+1 : ℕ) : ℝ)^7 * (C₁+2*C₂), by positivity, ?_⟩
  intro g hg hLg D V E N hE hb F hR₀ hR₁ hreg hwall hw₀ hw₁ hmass ν hν hcν hdist m hm hm₇ I v hv
  have hb' : 0 < D.b := zero_lt_one.trans_le hb
  let _ := hν
  let _ := CompactMinimumTools.siteMetric g.coarse
  let W₀ := D.ambientFamily V E none
  let W₁ := D.ambientFamily V E (some N)
  have h₀ : W₀ (fieldCoord V) = D.W V E := ambientFamily_base hE (n := none)
  have hmod : W₁ (fieldCoord V) = D.WM V E N := ambientFamily_base hE (n := some N)
  have hcν' : Bg.IsCoupling (euclidLaw D.b (W₀ (fieldCoord V)))
      (euclidLaw D.b (W₁ (fieldCoord V))) ν := by simpa only [h₀, hmod] using hcν
  have hs₀ := RegularFreeEnergy.contDiffAt_logIntegral D hb' (F.base_mem none) F.regular
  have hs₁ := RegularFreeEnergy.contDiffAt_logIntegral D hb' (F.base_mem (some N)) F.modified
  let A₀ := D.logIntegral V E none
  let A₁ := D.logIntegral V E (some N)
  have hdiff (v : Fin m → Amb (d+1)) :
      jet (fun q => A₁ q - A₀ q) V I v = jet A₁ V I v - jet A₀ V I v := by
    unfold jet
    rw [RegularJetEstimate.normalizedExtension_sub,
      fun_iteratedFDeriv_sub_apply (hs₁.of_le (by simp)) (hs₀.of_le (by simp))]
    rfl
  rw [← hdiff]
  have hcoeff (J : Fin m → Fin (d+1)) :
      |jet (fun q => A₁ q - A₀ q) V I (fun i => EuclideanSpace.single (J i) 1)| ≤
        (C₁+2*C₂) *
          Real.exp (-(min c cw / 4)*D.b - (responseRate γ ar Br r / 2)*diameter I) := by
    let label (i : Fin m) := (I i, J i)
    rw [hdiff, ← RegularFamily.free_energy_identity D V E (some N) hb'
      (F.base_mem (some N)) F.modified m label,
      ← RegularFamily.free_energy_identity D V E none hb' (F.base_mem none) F.regular m label]
    have hbnd₁ := h₁ hb (F.base_mem none) (F.base_mem (some N)) F.regular F.modified
      ν hν hcν' (fun J hJ hk => by
        rw [show D.ambientFamily V E none (fieldCoord V) = D.W V E from h₀,
          show D.ambientFamily V E (some N) (fieldCoord V) = D.WM V E N from hmod]
        exact coupled_pure_jets F hA hr.le hQ hH hB hb'.le hcw.le
          hreg hwall hw₀ hw₁ hcν hmass hdist J hJ hk) hm hm₇ label
    have h₀' := h₂ g hg hLg Prod.fst hb' F.regular (F.base_mem none)
      (by rwa [show D.ambientFamily V E none (fieldCoord V) = D.W V E from h₀])
      (fun J C hJ hk => by
        rw [show D.ambientFamily V E none (fieldCoord V) = D.W V E from h₀]
        obtain ⟨hM, hb⟩ := regular_jet_moment F.regular.1 (F.base_mem none) hA hw₀ hreg
          J C hJ (hk.trans (by decide))
        exact ⟨hM, hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB)
          (Real.exp_nonneg _))⟩) hm hm₇ label
    have h₁' := h₂ g hg hLg Prod.fst hb' F.modified (F.base_mem (some N))
      (by rwa [show D.ambientFamily V E (some N) (fieldCoord V) = D.WM V E N from hmod])
      (fun J C hJ hk => by
        rw [show D.ambientFamily V E (some N) (fieldCoord V) = D.WM V E N from hmod]
        exact modified_jet_moment F (by norm_num) hA hB (mul_nonneg hcw.le hb'.le) hw₁
          hreg hwall J C hJ (hk.trans (by decide))) hm hm₇ label
    have hbnd₂ := (abs_sub _ _).trans (add_le_add h₁' h₀')
    rw [← two_mul, ← mul_assoc] at hbnd₂
    convert interpolate_exponential_bounds hC₁.le (by positivity) hbnd₁ hbnd₂ using 1
    congr 2
    rw [show Prod.fst ∘ label = I from rfl]
    ring
  refine (RegularSizeEstimate.abs_jet_le_of_coordinate _ V I hcoeff v hv).trans ?_
  rw [mul_assoc]
  have hd : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  push_cast
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd hm₇) (by positivity)

end

end SigmaModel.RegularWallFreeEnergy




