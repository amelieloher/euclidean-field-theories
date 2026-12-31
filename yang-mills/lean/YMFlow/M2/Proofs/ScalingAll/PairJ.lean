module

public import YMFlow.M2.Proofs.ScalingAll.Jfour
public import YMFlow.M2.Proofs.ScalingAll.Four.Pair
public import YMFlow.M2.Proofs.ScalingAll.Four.Per
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Haar.Haar03
import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.Torus.Torus02

/-!
# The pulled kernel `J^*k` in Fourier space

For `J = J_{m,j}` (LiftAll `BodyOf` with the forms `Km`, `Kmj`) and a translation invariant scalar kernel
`k` with transverse symbol: `⟨J1_f, k J1_{f'}⟩ = (2π)⁻⁴ ∫_kbox e^{iu·(y-y')} M(u)_{ii'} du`, with
`M = K̂ᴴ conjSymbol_j(C_mᴴ k̂ C_m) K̂` (the alias change of variables, M1 `Symbols/Change`).
-/

public section

noncomputable section

open MeasureTheory Complex Matrix

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

/-- `Λ(q) = C_m(q) T̂_j(q)* K̂_{m+j}(ℓq)`. -/
@[expose] def Lam (p : BlockParams) (Km Kmj : Kern) (j : ℕ) (q : Dir → ℝ) : Matrix Dir Dir ℂ :=
  Km.transInv q * (That p.b p.r j (realK q))ᴴ * Kmj.symbolK (((p.b : ℝ) ^ j) • q)

/-- The symbol `K̂ᴴ conjSymbol_j(C_mᴴ k̂ C_m) K̂` of `J^*k`. -/
@[expose] def Mfun (p : BlockParams) (Km Kmj : Kern) (j : ℕ) (k : Kern) (u : Dir → ℝ) : Matrix Dir Dir ℂ :=
  (Kmj.symbolK u)ᴴ * conjSymbol p.b p.r j (fun q => (Km.transInv q)ᴴ * k.symbolK q * Km.transInv q) u *
    Kmj.symbolK u

theorem Mfun_def (p : BlockParams) (Km Kmj : Kern) (j : ℕ) (k : Kern) (u : Dir → ℝ) :
    Mfun p Km Kmj j k u = (Kmj.symbolK u)ᴴ *
      conjSymbol p.b p.r j (fun q => (Km.transInv q)ᴴ * k.symbolK q * Km.transInv q) u *
        Kmj.symbolK u := rfl

theorem fourierField_unitField (f : Link ℤ) (w : Dir → ℝ) :
    fourierField (unitField f) w = Pi.single f.2 (star (ewave w f.1)) := by
  funext i
  unfold fourierField unitField
  rw [tsum_eq_single f.1]
  · by_cases h : i = f.2
    · subst h; simp
    · simp [h, Prod.ext_iff]
  · intro x hx
    simp [Prod.ext_iff, hx]

theorem longliftOf_unit (p : BlockParams) (Km Kmj : Kern) (j : ℕ) (f : Link ℤ) (q : Dir → ℝ) :
    M2.LiftAll.longliftOf p Km Kmj j (unitField f) q =
      star (ewave (((p.b : ℝ) ^ j) • q) f.1) • (Lam p Km Kmj j q *ᵥ Pi.single f.2 1) := by
  unfold M2.LiftAll.longliftOf Lam
  rw [fourierField_unitField, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_smul,
    ← mulVec_smul]
  congr 3
  funext i
  simp [Pi.single_apply]

theorem dot_cols (M Y : Matrix Dir Dir ℂ) (i i' : Dir) :
    star (M *ᵥ Pi.single i 1) ⬝ᵥ (Y *ᵥ (M *ᵥ Pi.single i' 1)) = (Mᴴ * Y * M) i i' := by
  have hc : ∀ (A : Matrix Dir Dir ℂ) (c : Dir), A *ᵥ Pi.single c 1 = fun a => A a c := by
    intro A c; funext a; simp [mulVec, dotProduct, Pi.single_apply]
  rw [hc, hc]
  simp only [dotProduct, mulVec, Matrix.mul_apply, conjTranspose_apply, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem pair_entry (p : BlockParams) (Km Kmj : Kern) (j : ℕ) (k : Kern) (f f' : Link ℤ)
    (q : Dir → ℝ) :
    star (M2.LiftAll.longliftOf p Km Kmj j (unitField f) q) ⬝ᵥ
      (k.symbolK q *ᵥ M2.LiftAll.longliftOf p Km Kmj j (unitField f') q) =
    ewave (((p.b : ℝ) ^ j) • q) (f.1 - f'.1) *
      ((Lam p Km Kmj j q)ᴴ * k.symbolK q * Lam p Km Kmj j q) f.2 f'.2 := by
  rw [longliftOf_unit, longliftOf_unit, star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct,
    dot_cols, star_star, smul_eq_mul, smul_eq_mul, ← mul_assoc, sub_eq_add_neg, ewave_add,
    ← Lib.SUChart.star_ewave]
  ring

/-- The pointwise alias identity: `ℓ⁻⁴ Σ_z Φ(u_z) = e^{iu·x} M(u)_{ii'}`. -/
theorem alias_pt {p : BlockParams} (hb : Odd p.b) (Km Kmj : Kern) (j : ℕ) (k : Kern) (x : Pt ℤ)
    (i i' : Dir) (u : Dir → ℝ) :
    ((((p.b ^ j : ℕ) : ℝ) ^ 4)⁻¹ • ∑ z ∈ centredCube (p.b ^ j), ewave (((p.b : ℝ) ^ j) •
      Lib.Haar.fm ((p.b ^ j : ℕ) : ℝ) z u) x * ((Lam p Km Kmj j (Lib.Haar.fm ((p.b ^ j : ℕ) : ℝ) z u))ᴴ *
        k.symbolK (Lib.Haar.fm ((p.b ^ j : ℕ) : ℝ) z u) * Lam p Km Kmj j (Lib.Haar.fm ((p.b ^ j : ℕ) : ℝ) z u)) i i') =
      ewave u x * Mfun p Km Kmj j k u i i' := by
  simp only [← Lib.Haar.fineMom_eq, smul_fineMom hb, Lib.Torus.ewave_shift]
  unfold Mfun Lam
  rw [conjSymbol]
  simp only [smul_fineMom hb, Lib.Torus.symbolK_shift, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum,
    Finset.sum_mul, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, Finset.smul_sum]
  unfold ellC
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, smul_eq_mul, Matrix.mul_assoc]
  push_cast
  ring

/-- The alias change of variables for the pairing. -/
theorem alias_pair {p : BlockParams} (hb : Odd p.b) (Km Kmj : Kern) (j : ℕ) (k : Kern) (x : Pt ℤ)
    (i i' : Dir)
    (hΦ : IntegrableOn (fun q => ewave (((p.b : ℝ) ^ j) • q) x *
      ((Lam p Km Kmj j q)ᴴ * k.symbolK q * Lam p Km Kmj j q) i i') kbox) :
    (∫ q in kbox, ewave (((p.b : ℝ) ^ j) • q) x *
        ((Lam p Km Kmj j q)ᴴ * k.symbolK q * Lam p Km Kmj j q) i i' =
      ∫ u in kbox, ewave u x * Mfun p Km Kmj j k u i i') ∧
    IntegrableOn (fun u => ewave u x * Mfun p Km Kmj j k u i i') kbox := by
  have hℓ : Odd (p.b ^ j) := hb.pow
  have hint : ∀ z ∈ centredCube (p.b ^ j), IntegrableOn (fun u => ewave (((p.b : ℝ) ^ j) •
      Lib.Haar.fm ((p.b ^ j : ℕ) : ℝ) z u) x * ((Lam p Km Kmj j (Lib.Haar.fm ((p.b ^ j : ℕ) : ℝ) z u))ᴴ *
        k.symbolK (Lib.Haar.fm ((p.b ^ j : ℕ) : ℝ) z u) * Lam p Km Kmj j (Lib.Haar.fm ((p.b ^ j : ℕ) : ℝ) z u)) i i')
      kbox := fun z hz => Lib.Haar.integrableOn_fm_kbox hℓ _ hΦ hz
  have hpt := alias_pt hb Km Kmj j k x i i'
  refine ⟨?_, ?_⟩
  · rw [Lib.Haar.integral_kbox_decomp hℓ _ hΦ, ← integral_finsetSum _ hint, ← integral_smul]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  · have h := (integrable_finsetSum _ hint).smul ((((p.b ^ j : ℕ) : ℝ) ^ 4)⁻¹)
    refine h.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [Pi.smul_apply]
    exact hpt u

end YMFlow.M2.Proofs.ScalingAll
