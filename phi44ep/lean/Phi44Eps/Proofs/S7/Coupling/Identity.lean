module

public import Phi44Eps.Statements.S7.WeakStatements
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Reindex
import Phi44Eps.Proofs.S7.Coupling.Marginals
import Phi44Eps.Proofs.S7.Loops.Proof
import Phi44Eps.Proofs.S7.Running.Proof
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The coupling identity

Proposition 7.7, paper lines 2017–2042. The two same-vertex contact
contributions cancel after normalizing by the fourth power of susceptibility.
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace Coupling

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

private def contactIndices (m : ℕ) : Fin (m + 2) ≃ Option (Option (Fin m)) :=
  finSuccEquivLast.trans (Equiv.optionCongr finSuccEquivLast)

private theorem contactIndices_first (m : ℕ) (i : Fin m) :
    contactIndices m i.castSucc.castSucc = some (some i) := by
  simp [contactIndices]

private theorem contactIndices_middle (m : ℕ) :
    contactIndices m (Fin.last m).castSucc = some none := by simp [contactIndices]

private theorem contactIndices_last (m : ℕ) :
    contactIndices m (Fin.last (m + 1)) = none := by simp [contactIndices]

private def contactSites {m : ℕ} (hm : 0 < m) :
    (PinnedFamily Site m × Site × Site) ≃ PinnedFamily Site (m + 2) where
  toFun p := ⟨attachSite (attachSite p.1.1 p.2.1) p.2.2 ∘ contactIndices m, fun i hi => by
    let j : Fin m := ⟨0, hm⟩
    rw [show i = j.castSucc.castSucc from Fin.ext hi]
    simpa only [Function.comp_apply, contactIndices_first, attachSite, Option.elim_some] using p.1.2 j rfl⟩
  invFun x := (⟨fun i => x.1 i.castSucc.castSucc, fun i hi => x.2 _ hi⟩,
    x.1 (Fin.last m).castSucc, x.1 (Fin.last (m + 1)))
  left_inv p := by
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Prod.ext ?_ ?_)
    · exact congrArg (attachSite (attachSite p.1.1 p.2.1) p.2.2) (contactIndices_first m i)
    · exact congrArg (attachSite (attachSite p.1.1 p.2.1) p.2.2) (contactIndices_middle m)
    · exact congrArg (attachSite (attachSite p.1.1 p.2.1) p.2.2) (contactIndices_last m)
  right_inv x := by
    apply Subtype.ext
    funext j
    obtain ⟨i, rfl⟩ := (contactIndices m).symm.surjective j
    rcases i with _ | (_ | i)
    · rw [← contactIndices_last m, Equiv.symm_apply_apply]
      change attachSite (attachSite _ _) _ (contactIndices m (Fin.last (m + 1))) = _
      rw [contactIndices_last]
      rfl
    · rw [← contactIndices_middle m, Equiv.symm_apply_apply]
      change attachSite (attachSite _ _) _ (contactIndices m (Fin.last m).castSucc) = _
      rw [contactIndices_middle]
      rfl
    · rw [← contactIndices_first m i, Equiv.symm_apply_apply]
      change attachSite (attachSite _ _) _ (contactIndices m i.castSucc.castSucc) = _
      rw [contactIndices_first]
      rfl

private theorem shapeWeight_reindex {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (x : ι → Site) :
    shapeWeight ε g lam R (x ∘ e) = shapeWeight ε g lam R x := by
  have h := (jointCumulantReindex Field (cutLaw ε g lam R 0) ι κ e fun i φ => φ (x i)).2
  simp only [shapeWeight, signedCumulant, Fintype.card_congr e, Function.comp_apply, h]

/-- Pull the contact kernel out as a test against the pinned shape. -/
private theorem contact_shape_mass (h : ShapeSeriesConverge ε g lam R) {n : ℕ} (hn : 1 ≤ n) :
    HasSum (contactWeight (fun x => R ^ 3 * smoothingKernel R x) (2 * n) (shapeWeight ε g lam R))
      (shapeMass (contactShape R (shapeWeight ε g lam R) : (Fin (2 * n) → Site) → ℝ)) := by
  obtain ⟨c, hc, hsum⟩ := h.contact n hn
  let v (p : PinnedFamily Site (2 * n) × Site × Site) :=
    smoothingKernel R (p.2.1 - p.2.2) *
      signedCumulant (cutLaw ε g lam R 0) (attachSite (attachSite p.1.1 p.2.1) p.2.2)
  have hv : Summable v := by
    refine Summable.of_norm_bounded hsum.abs fun p => ?_
    change ‖v p‖ ≤ |v p * Real.exp (c * familyNorm p.1.1)|
    rw [Real.norm_eq_abs, abs_mul (v p) (Real.exp _), Real.abs_exp]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hc.le
      (Real.iSup_nonneg fun _ => norm_nonneg _)))
  let f (p : PinnedFamily Site (2 * n) × Site × Site) :=
    R ^ 3 * smoothingKernel R (p.2.1 - p.2.2) *
      shapeWeight ε g lam R (attachSite (attachSite p.1.1 p.2.1) p.2.2)
  let A := R ^ 3 * (R ^ ((n + 1 : ℝ) * alphaExp ε - 3 * n) /
    cutChi ε g lam R ^ (2 * (n + 1)))
  have hcard : Fintype.card (Option (Option (Fin (2 * n)))) / 2 = n + 1 := by
    simp only [Fintype.card_option, Fintype.card_fin]
    omega
  have hf : Summable f := by
    refine (hv.mul_left A).congr fun p => ?_
    simp only [f, A, v, shapeWeight, hcard, Nat.cast_add, Nat.cast_one]
    ring_nf
  have he : ∀ p, contactWeight (fun x => R ^ 3 * smoothingKernel R x) (2 * n)
      (shapeWeight ε g lam R) (contactSites (by omega : 0 < 2 * n) p) = f p := by
    intro p
    have e₀ : Fin.natAdd (2 * n) (0 : Fin 2) = (Fin.last (2 * n)).castSucc := by apply Fin.ext; simp
    have e₁ : Fin.natAdd (2 * n) (1 : Fin 2) = Fin.last (2 * n + 1) := by
      apply Fin.ext
      simp [Fin.natAdd, Nat.add_comm]
    let a := attachSite (attachSite p.1.1 p.2.1) p.2.2
    change R ^ 3 * smoothingKernel R
      ((a ∘ contactIndices (2 * n)) (Fin.natAdd (2 * n) 0) -
        (a ∘ contactIndices (2 * n)) (Fin.natAdd (2 * n) 1)) *
        shapeWeight ε g lam R (a ∘ contactIndices (2 * n)) = f p
    rw [shapeWeight_reindex, e₀, e₁]
    simp only [Function.comp_apply, contactIndices_middle, contactIndices_last, a, attachSite,
      Option.elim_some, Option.elim_none, f]
  have hs := hf.hasSum
  rw [hf.tsum_prod] at hs
  exact (contactSites (by omega : 0 < 2 * n)).hasSum_iff.mp
    (hs.congr_fun he)

private theorem sameVertex_count :
    (tripleSplits.filter fun B => (4 : Fin 6) ∈ B ↔ (5 : Fin 6) ∈ B).card = 4 := by decide

private theorem differentVertex_count :
    (tripleSplits.filter fun B => ¬ ((4 : Fin 6) ∈ B ↔ (5 : Fin 6) ∈ B)).card = 6 := by decide

private theorem contact_sextic_total (h : ShapeSeriesConverge ε g lam R)
    (he : ∀ x, profileWeight ε g lam R (-x) = profileWeight ε g lam R x)
    {k : Site → ℝ} {A : ℝ} (hk : ∀ x, |k x| ≤ A) :
    HasSum (fun x : PinnedFamily Site 6 => k (x.1 4 - x.1 5) * ∑ B ∈ tripleSplits, sexticTree ε g lam R B x.1)
      (4 * (∑' p : Site × Site, profileWeight ε g lam R p.1 * profileWeight ε g lam R p.2 * k (p.1 + p.2)) +
        6 * ∑' p : Site × Site × Site, k (p.1 + p.2.1 + p.2.2) * tripleWeight (profileWeight ε g lam R) p) := by
  have hsum := hasSum_sum (s := tripleSplits) fun B hB =>
    sextic_contact h he hk B ((mem_filter.mp hB).2.2)
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, sameVertex_count, differentVertex_count,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  exact hsum.congr_fun (fun x => mul_sum _ _ _)

private theorem beta_formula (hR : 0 < R) (h : ShapeSeriesConverge ε g lam R) :
    Summable (fun x : Site × Site × Site => smoothingKernel R x.1 *
      (twoPoint (cutLaw ε g lam R 0) x.2.1 * twoPoint (cutLaw ε g lam R 0) x.2.2 *
        twoPoint (cutLaw ε g lam R 0) (x.1 - x.2.1 - x.2.2))) ∧
    runningBeta ε g lam R = 18 * alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 *
      ∑' x : Site, R ^ 3 * smoothingKernel R x *
        siteConv (siteConv (profileWeight ε g lam R) (profileWeight ε g lam R)) (profileWeight ε g lam R) x := by
  let χ := cutChi ε g lam R
  let q := profileWeight ε g lam R
  let K := smoothingKernel R
  let k := fun x => R ^ 3 * K x
  let f (p : Site × Site × Site) := K p.1 *
    (twoPoint (cutLaw ε g lam R 0) p.2.1 * twoPoint (cutLaw ε g lam R 0) p.2.2 *
      twoPoint (cutLaw ε g lam R 0) (p.1 - p.2.1 - p.2.2))
  let F (p : Site × Site × Site) := k (p.1 + p.2.1 + p.2.2) * tripleWeight q p
  have hk (x : Site) : |k x| ≤ R ^ 3 := by
    change |R ^ 3 * smoothingKernel R x| ≤ R ^ 3
    rw [abs_mul, abs_of_pos (pow_pos hR _)]
    exact mul_le_of_le_one_right (pow_nonneg hR.le _) (smoothingKernel_abs_le_one R x)
  have ht := summable_triple_test h.profile.2 h.profile.1 hk
  have he (p : Site × Site × Site) : f (sumTriple p) = (χ ^ 3 / R ^ 3) * F p := by
    have ea : p.1 + p.2.1 + p.2.2 - p.1 - p.2.1 = p.2.2 := by abel
    change K (p.1 + p.2.1 + p.2.2) *
        (twoPoint (cutLaw ε g lam R 0) p.1 * twoPoint (cutLaw ε g lam R 0) p.2.1 *
          twoPoint (cutLaw ε g lam R 0) (p.1 + p.2.1 + p.2.2 - p.1 - p.2.1)) = _
    rw [ea]
    dsimp only [F, k, tripleWeight, q, profileWeight, χ]
    field_simp [hR.ne', h.chi_pos.ne']
  have hf := ((ht.mul_left (χ ^ 3 / R ^ 3)).congr (fun p => (he p).symm))
  refine ⟨sumTriple.summable_iff.mp hf, ?_⟩
  have hraw : (∑' p, f p) = (χ ^ 3 / R ^ 3) * ∑' p, F p := by
    rw [← sumTriple.tsum_eq f, ← tsum_mul_left]
    exact tsum_congr he
  have hscale : (R ^ (-alphaExp ε)) ^ 2 * R ^ 3 = R ^ (-ε) := by
    rw [← Real.rpow_natCast (R ^ (-alphaExp ε)) 2, ← Real.rpow_mul hR.le,
      ← Real.rpow_natCast R 3, ← Real.rpow_add hR]
    congr 1
    unfold alphaExp
    push_cast
    ring
  have htest := tsum_triple_test h.profile.2 h.profile.1 hk
  change 18 * alphaExp ε * R ^ (-ε) * cutMass ε R * (∑' p, f p) =
    18 * alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 *
      ∑' x, k x * siteConv (siteConv q q) q x
  rw [hraw, htest, ← hscale, runningMass, scaledChi]
  change _ = 18 * alphaExp ε * (cutMass ε R * χ) * (R ^ (-alphaExp ε) * χ) ^ 2 * (∑' p, F p)
  field_simp [hR.ne']

end Coupling

open Coupling in
/-- Proposition 7.7, the coupling identity at every length of finite susceptibility. -/
theorem couplingEquationIdentity : Phi44Eps.CouplingEquation.partIdentity.Stmt := by
  intro ε g lam R hp hR hχ
  obtain ⟨h, hρ, hσ, -, -⟩ := loopMasses ε g lam R hp hR hχ
  obtain ⟨hbSum, hb⟩ := beta_formula hR h
  refine ⟨h, hbSum, hb, ?_⟩
  have hd := (runningEquations ε g lam R hp hR hχ).2.2.2.2.2.2
  let k := fun x => R ^ 3 * smoothingKernel R x
  let q := profileWeight ε g lam R
  let u := runningCoupling ε g lam R
  let a₂ := ∑' p : Site × Site, q p.1 * q p.2 * k (p.1 + p.2)
  let a₃ := ∑' p : Site × Site × Site, k (p.1 + p.2.1 + p.2.2) * tripleWeight q p
  let M₄ := shapeMass (contactShape R (shapeWeight ε g lam R) : (Fin 2 → Site) → ℝ)
  let M₆ := shapeMass (contactShape R (shapeWeight ε g lam R) : (Fin 4 → Site) → ℝ)
  have hk (x : Site) : |k x| ≤ R ^ 3 := by
    change |R ^ 3 * smoothingKernel R x| ≤ R ^ 3
    rw [abs_mul, abs_of_pos (pow_pos hR _)]
    exact mul_le_of_le_one_right (pow_nonneg hR.le _) (smoothingKernel_abs_le_one R x)
  have he := profileWeight_neg hp hR
  have ht₄ := (quartic_contact h he hk).mul_left (6 * u)
  have ht₆ := (contact_sextic_total h he hk).mul_left (36 * scaledChi ε g lam R * u ^ 2)
  have h₄ : (∑' x : PinnedFamily Site 4, k (x.1 2 - x.1 3) * quarticRemainder ε g lam R x.1) =
      M₄ - 6 * u * a₂ := by
    refine Eq.trans ?_ ((contact_shape_mass h (n := 1) le_rfl).sub ht₄).tsum_eq
    refine tsum_congr fun x => ?_
    change k (x.1 2 - x.1 3) * (_ - _) =
      k (x.1 2 - x.1 3) * _ - 6 * u * (k (x.1 2 - x.1 3) * _)
    ring
  have h₆ : (∑' x : PinnedFamily Site 6, k (x.1 4 - x.1 5) * sexticRemainder ε g lam R x.1) =
      M₆ - 36 * scaledChi ε g lam R * u ^ 2 * (4 * a₂ + 6 * a₃) := by
    refine Eq.trans ?_ ((contact_shape_mass h (n := 2) (by decide)).sub ht₆).tsum_eq
    refine tsum_congr fun x => ?_
    change k (x.1 4 - x.1 5) * (_ - _) =
      k (x.1 4 - x.1 5) * _ - (36 * scaledChi ε g lam R * u ^ 2) * (k (x.1 4 - x.1 5) * _)
    ring
  have hbeta : runningBeta ε g lam R = 18 * alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 * a₃ :=
    hb.trans (congrArg _ (tsum_triple_test h.profile.2 h.profile.1 hk))
  have herr : couplingError ε g lam R =
      2 * alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 * u * (M₄ - 6 * u * a₂) -
      alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R / 12 *
        (M₆ - 36 * scaledChi ε g lam R * u ^ 2 * (4 * a₂ + 6 * a₃)) := by
    unfold couplingError
    exact congrArg₂ (· - ·) (congrArg _ h₄) (congrArg _ h₆)
  have hσu : couplingLoop ε g lam R * u =
      alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R / 12 * M₆ := by
    rw [hσ]
    change _ / (12 * u) * M₆ * u = _
    field_simp [show u ≠ 0 from h.coupling_pos.ne']
  refine hd.congr_deriv ?_
  congr 1
  change (ε + 4 * massLoop ε g lam R - couplingLoop ε g lam R) * u =
    ε * u - runningBeta ε g lam R * u ^ 2 + couplingError ε g lam R
  rw [sub_mul, add_mul, hσu, hρ, hbeta, herr]
  change ε * u + 4 * (_ / 2 * M₄) * u - _ = _
  ring

end Phi44Eps.Proofs
