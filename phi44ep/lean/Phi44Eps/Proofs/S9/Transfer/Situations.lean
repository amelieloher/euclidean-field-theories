module

public import Phi44Eps.Proofs.S9.Transfer.System
public import Phi44Eps.Statements.S9.Transfer
import Phi44Eps.Proofs.S9.PathPosed.Kernels
import Phi44Eps.Proofs.S9.PathPosed.Main
import Phi44Eps.Proofs.S9.PathPosed.Systems

/-!
# The systems of the situations (a) and (b)

The data of the two situations of Theorem 9.10 satisfy `IsLawSystem`, if the bounds of Proposition 9.3 hold for the laws at the lengths in `[a,b]` (`exists_isLawSystem_one`, `exists_isLawSystem_two`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.Transfer

open PathPosed

/-! ### Situation (b) -/

/-- The data of situation (b): one law on `ℤ³`. -/
@[expose] noncomputable def oneLawData (ε : ℝ) (g : ℝ≥0∞) (lam s C₀ C : ℝ) (Cl cl : ℕ → ℝ) (qb : Site → Unit × Site → ℝ≥0∞) (G : Site → ℝ≥0∞) : LawData Site Unit where
  ε := ε
  g _ := g
  lam _ := lam
  ν _ := 1
  κ _ := 1
  e _ := 1
  ρ j := j.2
  q u x j := flowKernel ε u (x - j.2)
  Q _ u := flowKernel ε u
  s _ := s
  C₀ := C₀
  C _ := C
  Cl _ := Cl
  cl _ := cl
  qb := qb
  G _ := G

theorem lawSource_one (h : Field) : PathPosed.lawSource (fun j : Unit × Site => j.2) (fun _ => (1 : ℝ)) () h = h := by
  funext y
  rw [PathPosed.lawSource, one_mul]

theorem exists_isLawSystem_one {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) {g : ℝ≥0∞} {lam C : ℝ} {Cl cl : ℕ → ℝ} (HL : LawBounds ε g lam C Cl cl (Icc a b)) :
    ∃ (s C₀ : ℝ) (qb : Site → Unit × Site → ℝ≥0∞) (G : Site → ℝ≥0∞), IsLawSystem (latticeBackwardSystem ε g lam) a b (oneLawData ε g lam s C₀ C Cl cl qb G) := by
  have ha0 := one_pos.trans_le ha
  have hb0 := ha0.trans_le hab
  obtain ⟨G, hG⟩ := exists_isMeanFamily hε HL.param one_pos ha0 hab (by simpa only [one_mul] using HL.chi)
  obtain ⟨C₁, hC₁, hq⟩ := exists_flowKernel_le ε ha0 hab
  have hpos (x : Site) : ‖siteToSpace x‖ ≤ 1 * ‖siteToSpace x‖ := (one_mul _).ge
  have Hd := isDriftData_of_exp (I := Unit) (pos := siteToSpace) (ρ := fun j => j.2) (q := fun u x j => flowKernel ε u (x - j.2) / u) (fun _ => hG) (E := fun _ => 1)
    (fun _ => zero_le_one) (fun _ y => hpos y) hC₁ (s := fun _ => 1 / (b + 1)) (fun _ => by positivity) (η := fun _ => siteToSpace) (C := fun _ => 1) (fun _ => zero_le_one)
    (fun _ x => hpos x) (fun u hu x _ z => by rw [← siteToSpace_sub]; exact hq u hu _) fun x j => continuousOn_flowKernel ε ha0 _
  refine ⟨1 / (b + 1), b * C₁, _, G, ⟨hε, ha0, hab, Hd, fun _ => ?_, fun _ => one_pos, fun _ => (one_mul a).ge.trans' ha, fun u h x => ?_, fun u h v x => ?_, fun _ u y y' => ?_, fun x y => continuousOn_flowKernel ε ha0 _, fun x j => ?_, fun _ => by change 0 < 1 / (b + 1); positivity,
    mul_nonneg hb0.le hC₁, fun u hu x _ z => ?_, fun _ => one_pos, fun _ z z' => ?_, fun _ z => (one_mul _).symm, (backwardPathWellPosed ε hε a b ha0 hab).2 g lam HL.param HL.chi⟩⟩
  · change LawBounds ε g lam C Cl cl (Icc (1 * a) (1 * b))
    rwa [one_mul, one_mul]
  · change ∑' y, flowKernel ε u (x - y) * fieldMean (cutLaw ε g lam u h) y = ∑ i : Unit, ∑' z, flowKernel ε u (x - z) * (1 * fieldMean (cutLaw ε g lam (1 * u) (PathPosed.lawSource (fun j : Unit × Site => j.2) (fun _ => (1 : ℝ)) i h)) z)
    rw [Finset.univ_unique, Finset.sum_singleton]
    exact tsum_congr fun y => by rw [show (default : Unit) = () from rfl, lawSource_one, one_mul, one_mul]
  · change ∑' p : Site × Site, flowKernel ε u (x - p.1) * fieldCov (cutLaw ε g lam u h) p.1 p.2 * v p.2 = ∑ i : Unit, ∑' p : Site × Site, flowKernel ε u (x - p.1) *
      (1 * fieldCov (cutLaw ε g lam (1 * u) (PathPosed.lawSource (fun j : Unit × Site => j.2) (fun _ => (1 : ℝ)) i h)) p.1 p.2 * PathPosed.lawSource (fun j : Unit × Site => j.2) (fun _ => (1 : ℝ)) i v p.2)
    rw [Finset.univ_unique, Finset.sum_singleton]
    exact tsum_congr fun p => by rw [show (default : Unit) = () from rfl, lawSource_one, lawSource_one, one_mul, one_mul, mul_assoc]
  · change 1 * 1 * flowKernel ε u (y - y') = flowKernel ε u (y - y')
    rw [one_mul, one_mul]
  · refine ((continuousOn_flowKernel ε (b := b) ha0 (x - j.2)).mul continuousOn_id).congr fun u hu => ?_
    exact (div_mul_cancel₀ _ (ha0.trans_le hu.1).ne').symm
  · have hu0 := ha0.trans_le hu.1
    have h1 := hq u hu (x - z)
    rw [abs_div, abs_of_pos hu0, div_le_iff₀ hu0] at h1
    change |flowKernel ε u (x - z)| ≤ b * C₁ * Real.exp (-(1 / (b + 1) * ‖siteToSpace x - siteToSpace z‖))
    rw [← siteToSpace_sub]
    have h2 : 0 ≤ C₁ * Real.exp (-(1 / (b + 1) * siteNorm (x - z))) := by positivity
    refine h1.trans ((mul_le_mul_of_nonneg_left hu.2 h2).trans_eq ?_)
    rw [siteNorm]
    ring
  · change ‖siteToSpace z - siteToSpace z'‖ = 1 * siteNorm (z - z')
    rw [one_mul, ← siteToSpace_sub]
    rfl

/-! ### Situation (a) -/

/-- The data of situation (a): two laws, with the points `O_i(y/N_i)`. -/
@[expose] noncomputable def twoLawData (ε : ℝ) (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (s C₀ : ℝ) (C : Fin 2 → ℝ) (Cl cl : Fin 2 → ℕ → ℝ) (qb : Space → Fin 2 × Site → ℝ≥0∞) (G : Fin 2 → Site → ℝ≥0∞) : LawData Space (Fin 2) where
  ε := ε
  g := g
  lam := lam
  ν := N
  κ i := N i ^ (-((3 + alphaExp ε) / 2))
  e i := (N i)⁻¹
  ρ j := O j.1 (scaledSite (N j.1) j.2)
  q u x j := cutDensity ε u (x - O j.1 (scaledSite (N j.1) j.2)) / 2
  Q i u y := N i ^ (-(3 + alphaExp ε)) * cutDensity ε u (scaledSite (N i) y)
  s _ := s
  C₀ := C₀
  C := C
  Cl := Cl
  cl := cl
  qb := qb
  G := G

theorem cutDensity_isometry (ε u : ℝ) (O : Space ≃ₗᵢ[ℝ] Space) (x : Space) : cutDensity ε u (O x) = cutDensity ε u x := by
  rw [cutDensity, cutDensity, spaceHeatKernel, spaceHeatKernel, LinearIsometryEquiv.norm_map]

theorem scaledSite_sub (L : ℝ) (y y' : Site) : scaledSite L (y - y') = scaledSite L y - scaledSite L y' := by
  rw [scaledSite, scaledSite, scaledSite, siteToSpace_sub, smul_sub]

theorem exists_isLawSystem_two {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) {N : Fin 2 → ℝ} (hN : ∀ i, 0 < N i) (haN : ∀ i, 1 ≤ N i * a) {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) {C : Fin 2 → ℝ}
    {Cl cl : Fin 2 → ℕ → ℝ} (HL : ∀ i, LawBounds ε (g i) (lam i) (C i) (Cl i) (cl i) (Icc (N i * a) (N i * b))) :
    ∃ (s C₀ : ℝ) (qb : Space → Fin 2 × Site → ℝ≥0∞) (G : Fin 2 → Site → ℝ≥0∞), IsLawSystem (twoLawBackwardSystem ε N g lam O) a b (twoLawData ε N g lam O s C₀ C Cl cl qb G) := by
  have hb0 := ha0.trans_le hab
  have hχ (i : Fin 2) : ∀ u ∈ Icc a b, cutSusceptibility ε (g i) (lam i) (N i * u) < ⊤ := fun u hu => (HL i).chi _ ⟨mul_le_mul_of_nonneg_left hu.1 (hN i).le, mul_le_mul_of_nonneg_left hu.2 (hN i).le⟩
  choose G hG using fun i => exists_isMeanFamily hε (HL i).param (hN i) ha0 hab (hχ i)
  obtain ⟨C₁, hC₁, hq⟩ := exists_cutDensity_le ε ha0 hab
  have hO (i : Fin 2) (x : Space) (z : Site) : 1 / b * ‖x - O i (scaledSite (N i) z)‖ = 1 / b * (N i)⁻¹ * ‖N i • (O i).symm x - siteToSpace z‖ := by
    have h1 : x - O i (scaledSite (N i) z) = O i ((N i)⁻¹ • (N i • (O i).symm x - siteToSpace z)) := by
      rw [smul_sub, inv_smul_smul₀ (hN i).ne', map_sub, LinearIsometryEquiv.apply_symm_apply, scaledSite]
    rw [h1, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hN i).le), mul_assoc]
  have hnorm (i : Fin 2) (y : Site) : ‖O i (scaledSite (N i) y)‖ = (N i)⁻¹ * siteNorm y := by
    rw [LinearIsometryEquiv.norm_map, scaledSite, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hN i).le)]
    rfl
  have Hd := isDriftData_of_exp (I := Fin 2) (pos := fun x : Space => x) (ρ := fun j => O j.1 (scaledSite (N j.1) j.2)) (q := fun u x j => cutDensity ε u (x - O j.1 (scaledSite (N j.1) j.2)) / 2 / u) hG
    (E := fun i => (N i)⁻¹) (fun i => inv_nonneg.2 (hN i).le) (fun i y => (hnorm i y).le) hC₁ (s := fun i => 1 / b * (N i)⁻¹) (fun i => by have := hN i; positivity) (η := fun i x => N i • (O i).symm x) (C := N) (fun i => (hN i).le)
    (fun i x => by rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (hN i).le]) (fun u hu x i z => (hq u hu _).trans_eq (by rw [hO])) fun x j => continuousOn_cutDensity ε ha0 _
  refine ⟨1 / b, b * C₁, _, G, ⟨hε, ha0, hab, Hd, HL, hN, haN, fun u h x => ?_, fun u h v x => ?_, fun i u y y' => ?_, fun x y => ?_, fun x j => ?_, fun _ => one_div_pos.2 hb0,
    mul_nonneg hb0.le hC₁, fun u hu x i z => ?_, fun i => inv_pos.2 (hN i), fun i z z' => ?_, hnorm, (backwardPathWellPosed ε hε a b ha0 hab).1 N g lam O hN (fun i => (HL i).param) hχ⟩⟩
  · change (∑ i, _) / 2 = ∑ i, _
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← tsum_div_const]
    refine tsum_congr fun z => ?_
    exact mul_div_right_comm _ _ _
  · change (∑ i, _) / 2 = ∑ i, _
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← tsum_div_const]
    refine tsum_congr fun p => ?_
    exact mul_div_right_comm _ _ _
  · change N i ^ (-((3 + alphaExp ε) / 2)) * N i ^ (-((3 + alphaExp ε) / 2)) * cutDensity ε u (O i (scaledSite (N i) y) - O i (scaledSite (N i) y')) = N i ^ (-(3 + alphaExp ε)) * cutDensity ε u (scaledSite (N i) (y - y'))
    rw [← Real.rpow_add (hN i), ← map_sub, cutDensity_isometry, scaledSite_sub]
    congr 2
    ring
  · refine ((continuousOn_cutDensity ε (b := b) ha0 (x - y)).const_mul 2).congr fun u _ => ?_
    change cutDensity ε u (x - y) / u = 2 * (cutDensity ε u (x - y) / 2 / u)
    ring
  · refine ((continuousOn_cutDensity ε (b := b) ha0 (x - O j.1 (scaledSite (N j.1) j.2))).mul continuousOn_id).congr fun u hu => ?_
    exact (div_mul_cancel₀ _ (ha0.trans_le hu.1).ne').symm
  · have hu0 := ha0.trans_le hu.1
    have h1 := hq u hu (x - O i (scaledSite (N i) z))
    rw [abs_div, abs_of_pos hu0, div_le_iff₀ hu0] at h1
    have h2 : 0 ≤ C₁ * Real.exp (-(1 / b * ‖x - O i (scaledSite (N i) z)‖)) := by positivity
    refine h1.trans ((mul_le_mul_of_nonneg_left hu.2 h2).trans_eq ?_)
    change _ = b * C₁ * Real.exp (-(1 / b * ‖x - O i (scaledSite (N i) z)‖))
    ring
  · change ‖O i (scaledSite (N i) z) - O i (scaledSite (N i) z')‖ = (N i)⁻¹ * siteNorm (z - z')
    rw [← map_sub, ← scaledSite_sub, hnorm]

end Phi44Eps.Proofs.Transfer
