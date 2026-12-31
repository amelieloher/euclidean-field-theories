module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.PSeries
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.OneStep
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Laplace.Laplace01
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.Resolvent.Resolvent09
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Series.Series07
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor36
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Torus.Torus02
public import YMFlow.Lib.Torus.Torus06
public import YMFlow.Lib.Torus.Torus08

/-!
# YMFlow.Lib.Torus.Torus11

Library subject `Torus`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Km.Tjz`
- `YMFlow.M1.Proofs.Symbols.GreenShift`
- `YMFlow.M1.Proofs.Km.Ghat`
- `YMFlow.M1.Proofs.PerRule.TorusLift`
- `YMFlow.M1.Proofs.Normal.Assemble`
- `YMFlow.M1.Proofs.PerRule.Reidx`
- `YMFlow.M1.Proofs.Normal.Torus`
- `YMFlow.M1.Proofs.PerRule.Sum`
- `YMFlow.M1.Proofs.PerRule.Swap`
- `YMFlow.M1.Proofs.Data.Realize`
- `YMFlow.M1.Proofs.Data.PartD`
- `YMFlow.M1.Proofs.Normal.WSymbol`
- `YMFlow.M1.Proofs.PerRule.AsmForm`
- `YMFlow.M1.Proofs.Normal.WSymbol2`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open YMFlow Matrix
open scoped ComplexConjugate

theorem dz_period {b : ℕ} (hb : b ≠ 0) (m : ℕ) (k : Dir → ℝ) (z q : Pt ℤ) :
    Dz b m (z + ((b ^ m : ℕ) : ℤ) • q) (realK k) = Dz b m z (realK k) := by
  rw [dz_eq, dz_eq, fineMom_period b m hb, YMFlow.Lib.Taylor.hsq_add_int]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow Matrix

theorem dirichletAvg_period (ℓ : ℕ) (u : ℂ) (n : ℤ) :
    dirichletAvg ℓ (u + 2 * Real.pi * (n : ℂ)) = dirichletAvg ℓ u := by
  unfold dirichletAvg
  simp_rw [YMFlow.Lib.Torus.exp_int_period_Symbols]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow Matrix
open scoped ComplexConjugate

/-- `D_b(κ_{1,z₁}) D_{ℓ_j}(κ_z) = D_{ℓ_{j+1}}(κ_z)` for `z = z₁ + b z₂`. -/
theorem dk_mul {b : ℕ} (hb : Odd b) (j : ℕ) (k : Dir → ℝ) (z₁ z₂ : Pt ℤ) (α : Dir) :
    dk b 1 k z₁ α * dk b j (fineMom b 1 k z₁) z₂ α = dk b (j + 1) k (z₁ + (b : ℤ) • z₂) α := by
  have hℓ : ((b ^ j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pow_pos (Nat.pos_of_ne_zero (by rintro rfl; simp at hb)) j).ne'
  have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; simp at hb)
  have h1 : ((fineMom b 1 k z₁ α : ℝ) : ℂ) =
      ((b ^ j : ℕ) : ℂ) * ((fineMom b (j + 1) k (z₁ + (b : ℤ) • z₂) α : ℝ) : ℂ) +
        2 * Real.pi * ((-(z₂ α) : ℤ) : ℂ) := by
    rw [fineMom_cast, fineMom_cast]
    push_cast
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    simp only [pow_succ, pow_zero, one_mul]
    field_simp
    ring
  have h2 : ((fineMom b j (fineMom b 1 k z₁) z₂ α : ℝ) : ℂ) =
      ((fineMom b (j + 1) k (z₁ + (b : ℤ) • z₂) α : ℝ) : ℂ) := by
    rw [fineMom_cast, fineMom_cast, fineMom_cast]
    push_cast
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    simp only [pow_succ, pow_zero, one_mul]
    field_simp
    ring
  unfold dk
  rw [h2, pow_one, h1, dirichletAvg_period]
  have := dirichletAvg_mul (b := b) (ℓ := b ^ j) hb (hb.pow (n := j))
    ((fineMom b (j + 1) k (z₁ + (b : ℤ) • z₂) α : ℝ) : ℂ)
  rw [this, pow_succ]

theorem tjz_mul {b : ℕ} (hb : Odd b) (r j : ℕ) (k : Dir → ℝ) (z₁ z₂ : Pt ℤ) :
    tjz b r 1 z₁ (realK k) * tjz b r j z₂ (realK (fineMom b 1 k z₁)) =
      tjz b r (j + 1) (z₁ + (b : ℤ) • z₂) (realK k) := by
  rw [tjz_eq_dk, tjz_eq_dk, tjz_eq_dk, diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [← dk_mul hb j k z₁ z₂]
  rw [ellC_succ b j]
  have hp : ∏ α, ((dk b 1 k z₁ α * dk b j (fineMom b 1 k z₁) z₂ α) ^ 2) ^ r =
      (∏ α, (dk b 1 k z₁ α ^ 2) ^ r) * ∏ α, (dk b j (fineMom b 1 k z₁) z₂ α ^ 2) ^ r := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun α _ => by ring
  rw [hp]
  ring

theorem tjz_period {b : ℕ} (hb : b ≠ 0) (r j : ℕ) (k : Dir → ℝ) (z q : Pt ℤ) :
    tjz b r j (z + ((b ^ j : ℕ) : ℤ) • q) (realK k) = tjz b r j z (realK k) := by
  rw [tjz_eq_dk, tjz_eq_dk]
  have : ∀ α, dk b j k (z + ((b ^ j : ℕ) : ℤ) • q) α = dk b j k z α := fun α => by
    unfold dk
    rw [fineMom_period b j hb]
    simp only [Pi.add_apply]
    push_cast
    exact dirichletAvg_period (b ^ j) _ (q α)
  simp only [this]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem part1 {b : ℕ} (hb : Odd b) (r j : ℕ) (k : Dir → ℝ) :
    ∑ z₁ ∈ centredCube (b ^ 1), tjz b r 1 z₁ (realK k) *
        ∑ z₂ ∈ centredCube (b ^ j), tjz b r j z₂ (realK (fineMom b 1 k z₁)) =
      ∑ z ∈ centredCube (b ^ (j + 1)), tjz b r (j + 1) z (realK k) := by
  simp only [Finset.mul_sum, tjz_mul hb, pow_one]
  rw [sum_cc_mul hb (hb.pow (n := j)) (fun z => tjz b r (j + 1) z (realK k)), ← pow_succ']

theorem part2 {b : ℕ} (hb : Odd b) (r m : ℕ) (k : Dir → ℝ) :
    ∑ z₁ ∈ centredCube (b ^ 1), tjz b r 1 z₁ (realK k) *
        ∑ z₂ ∈ centredCube (b ^ m), (Dz b m z₂ (realK (fineMom b 1 k z₁)))⁻¹ •
          tjz b r m z₂ (realK (fineMom b 1 k z₁)) =
      ∑ z ∈ centredCube (b ^ (m + 1)), (Dz b (m + 1) z (realK k))⁻¹ • tjz b r (m + 1) z (realK k) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  simp only [Finset.mul_sum, Matrix.mul_smul, tjz_mul hb, dz_alias hb0, pow_one]
  rw [sum_cc_mul hb (hb.pow (n := m))
    (fun z => (Dz b (m + 1) z (realK k))⁻¹ • tjz b r (m + 1) z (realK k)), ← pow_succ']

/-- The recursion `Ĝ_{m+1} = 1 + T Ĝ_m T*` at the level of symbols. -/
theorem ghat_succ {b : ℕ} (hb : Odd b) (r m : ℕ) (k : Dir → ℝ) :
    Ghat b r (m + 1) (realK k) =
      1 + conjSymbol b r 1 (fun u => Ghat b r m (realK u)) k := by
  rw [conjSymbol_diag hb r 1 _ (fun u => ghat_isDiag b r m u) k]
  have e1 : ∑ z₁ ∈ centredCube (b ^ 1), tjz b r 1 z₁ (realK k) * Ghat b r m (realK (fineMom b 1 k z₁)) =
      (∑ j ∈ Finset.range m, ∑ z ∈ centredCube (b ^ (j + 1)), tjz b r (j + 1) z (realK k)) +
        ∑ z ∈ centredCube (b ^ (m + 1)), (Dz b (m + 1) z (realK k))⁻¹ • tjz b r (m + 1) z (realK k) := by
    unfold Ghat
    simp only [Matrix.mul_add, Finset.sum_add_distrib]
    congr 1
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← part1 hb r j k]
      simp only [Finset.mul_sum]
    · exact part2 hb r m k
  rw [e1]
  have e2 : Ghat b r (m + 1) (realK k) =
      (∑ j ∈ Finset.range m, ∑ z ∈ centredCube (b ^ (j + 1)), tjz b r (j + 1) z (realK k)) +
        ∑ z ∈ centredCube (b ^ (m + 1)), (Dz b (m + 1) z (realK k))⁻¹ • tjz b r (m + 1) z (realK k) +
        ∑ z ∈ centredCube (b ^ 0), tjz b r 0 z (realK k) := by
    unfold Ghat
    rw [Finset.sum_range_succ']
    abel
  rw [e2, pow_zero, centredCube_one, Finset.sum_singleton, tjz_zero_zero]
  abel

theorem ghat_shift {b : ℕ} (hb : Odd b) (r m : ℕ) (k : Dir → ℝ) (n : Pt ℤ) :
    Ghat b r m (realK (k + fun α => 2 * Real.pi * (n α : ℝ))) = Ghat b r m (realK k) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  unfold Ghat
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [tjz_shift]
    exact sum_cc_shift (hb.pow (n := j)) (fun z => tjz b r j z (realK k))
      (fun z q => tjz_period hb0 r j k z q) n
  · simp only [tjz_shift, dz_shift]
    exact sum_cc_shift (hb.pow (n := m)) (fun z => (Dz b m z (realK k))⁻¹ • tjz b r m z (realK k))
      (fun z q => by simp only [tjz_period hb0, dz_period hb0]) n

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {L : ℕ+}

/-- The choices of one link `f_k` of `X` above `e_k` (seen from `x`) for each `k`. -/
abbrev LiftsIn (L : ℕ+) (x : Pt (Torus L)) (X : Finset (Link ℤ)) {l : ℕ} (es : Fin l → Link (Torus L)) :=
  ∀ i, {f : X // YMFlow.Lib.SUChart.tau L x f.1 = es i}

open Classical in
theorem derivX_tTerm_flat (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ))
    (hdep : DependsOn (a X) (X : Set (Link ℤ))) (x : Pt (Torus L)) {l : ℕ}
    (es : Fin l → Link (Torus L)) (Xs : Fin l → Lie N)
    (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (a X) X) :
    derivX (tTerm a L x X) (UL L) 1 l (fun i p => atLink (es i) (Xs i) p.1) =
      ∑ r : LiftsIn L x X es, derivForm (a X) X l (fun i => (r i).1.1) Xs := by
  have hF : ContDiffAt ℝ l (chart (a X) X 1) (readL N L x X 0) := by
    rw [map_zero]; exact (hCk 1).of_le (by exact_mod_cast le_top)
  have e1 : derivX (tTerm a L x X) (UL L) 1 l = iteratedFDeriv ℝ l (chart (a X) X 1 ∘ readL N L x X) 0 := by
    unfold derivX
    rw [chart_tTerm a x X hdep]
    rfl
  rw [e1, YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at (readL N L x X) hF le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hv : ∀ i, readL N L x X (fun p => atLink (es i) (Xs i) p.1) =
      ∑ f : {f : X // YMFlow.Lib.SUChart.tau L x f.1 = es i}, Pi.single f.1 (Xs i) := by
    intro i
    funext e
    show atLink (es i) (Xs i) (YMFlow.Lib.SUChart.tau L x e.1) = _
    rw [Finset.sum_apply]
    by_cases h : YMFlow.Lib.SUChart.tau L x e.1 = es i
    · rw [Finset.sum_eq_single ⟨e, h⟩]
      · simp [atLink, h]
      · intro b _ hb
        have : b.1 ≠ e := fun hh => hb (Subtype.ext hh)
        simp [this.symm]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · have : ∀ b : {f : X // YMFlow.Lib.SUChart.tau L x f.1 = es i}, (Pi.single b.1 (Xs i) : X → Lie N) e = 0 := by
        intro b
        have : b.1 ≠ e := fun hh => h (hh ▸ b.2)
        simp [this.symm]
      simp [this, atLink, h]
  simp only [map_zero, hv]
  rw [ContinuousMultilinearMap.map_sum _ (fun i (f : {f : X // YMFlow.Lib.SUChart.tau L x f.1 = es i}) =>
    (Pi.single f.1 (Xs i) : X → Lie N))]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [derivForm, (r _).1.2]
  rfl

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.LocalTerms
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem kernel_row_summable (W : LocalTerms N c Cj) (i i' : Dir) :
    Summable fun z : Pt ℤ => |W.kernel (0, i) (z, i')| := by
  have := YMFlow.Lib.Series.summable_symbol_row W 0 i i'
  refine this.congr fun z => ?_
  simp [Complex.norm_real]

/-- The second-derivative bounds pass to the normalized family. -/
theorem secondDerivBounds_normalize {C : ℝ} (W : LocalTerms N c Cj) (hd : SecondDerivBounds W C)
    (h0 : ∀ k, curlKern.symbolK k = symbolK0 k) (Cj' : ℕ → ℝ)
    (h : ∀ j, 2 * Real.exp c * Cj j ≤ Cj' j) :
    SecondDerivBounds (YMFlow.Lib.OneStep.widenLT (YMFlow.Lib.OneStep.normLT W) Cj' h) C := by
  have hk : (YMFlow.Lib.OneStep.widenLT (YMFlow.Lib.OneStep.normLT W) Cj' h).kernel = Kern.pointAvg W.kernel := YMFlow.Lib.Taylor.kernel_normalize W
  refine ⟨fun A => ?_, fun k => ?_⟩
  · rw [hk]
    exact bounds_pointAvg W.kernel hd.1 A
  · have hs : (YMFlow.Lib.OneStep.widenLT (YMFlow.Lib.OneStep.normLT W) Cj' h).symbol k = (Kern.pointAvg W.kernel).symbolK k := by
      show (YMFlow.Lib.OneStep.widenLT (YMFlow.Lib.OneStep.normLT W) Cj' h).kernel.symbolK k = _
      rw [hk]
    rw [hs]
    exact symbol_bound_pointAvg W.kernel (YMFlow.Lib.Resolvent.kernel_transInv W) (kernel_row_summable W) h0 C hd.2 k

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped Matrix.Norms.Frobenius
variable {L : ℕ+} {j : ℕ}

theorem proj_liftPt (x : Pt (Torus L)) : proj L (liftPt x) = x := by
  funext i
  simp [proj, liftPt]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.LocalTerms
open scoped ENNReal NNReal
variable {N : ℕ}

theorem pull_translate_periodic (L : ℕ+) (σ : PointSym) (U : Field (Torus L) (SU N))
    (x : Pt (Torus L)) :
    (σ.toSym : Sym ℤ).pull (translate (liftPt x) (periodic L U)) =
      translate (liftPt (apEquiv L σ x)) (periodic L ((σ.toSym : Sym (Torus L)).pull U)) := by
  have h : proj L (liftPt x) = proj L (YMFlow.Lib.LatticeSym.ap σ (liftPt (apEquiv L σ x))) := by
    rw [YMFlow.Lib.LatticeSym.proj_ap, YMFlow.Lib.Torus.proj_liftPt, YMFlow.Lib.Torus.proj_liftPt]
    exact ((apEquiv L σ).left_inv x).symm
  rw [translate_periodic_congr L h, translate_pull, periodic_pull]

theorem sum_pull_eq (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) {L : ℕ+}
    (σ : PointSym) (U : Field (Torus L) (SU N)) :
    ∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ),
        a (YMFlow.Lib.OneStep.Xs σ Y) ((σ.toSym : Sym ℤ).pull (translate (liftPt x) (periodic L U))) =
      torusSum a ((σ.toSym : Sym (Torus L)).pull U) := by
  have h1 : ∀ x : Pt (Torus L), ∑' Y : Finset (Link ℤ),
      a (YMFlow.Lib.OneStep.Xs σ Y) ((σ.toSym : Sym ℤ).pull (translate (liftPt x) (periodic L U))) =
      ∑' X : Finset (Link ℤ),
        a X ((σ.toSym : Sym ℤ).pull (translate (liftPt x) (periodic L U))) := fun x =>
    (YMFlow.Lib.LatticeSym.setEquiv (inversePointSym σ)).tsum_eq
      (fun X => a X ((σ.toSym : Sym ℤ).pull (translate (liftPt x) (periodic L U))))
  simp_rw [h1, pull_translate_periodic]
  unfold torusSum
  exact Equiv.sum_comp (apEquiv L σ) (fun x' => ∑' X : Finset (Link ℤ),
    a X (translate (liftPt x') (periodic L ((σ.toSym : Sym (Torus L)).pull U))))

/-- The torus sum of the normalized family is the torus sum of the family minus its value at the flat
field (note, proof of Statement 2.16: centering, averaging, and the symmetry of the torus sum). -/
theorem torusSum_normalize {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {L : ℕ+}
    (hsym : SymInv (torusSum W.a (L := L))) (U : Field (Torus L) (SU N)) :
    torusSum (normalizeFamily W.a) U = torusSum W.a U - torusSum W.a (1 : Field (Torus L) (SU N)) := by
  set V : Pt (Torus L) → Field ℤ (SU N) := fun x => translate (liftPt x) (periodic L U) with hV
  have key : ∀ x : Pt (Torus L), ∑' Y : Finset (Link ℤ), normalizeFamily W.a Y (V x) =
      (Fintype.card PointSym : ℝ)⁻¹ * ∑ σ : PointSym,
        (∑' Y : Finset (Link ℤ), W.a (YMFlow.Lib.OneStep.Xs σ Y) ((σ.toSym : Sym ℤ).pull (V x)) -
          ∑' Y : Finset (Link ℤ), W.a (YMFlow.Lib.OneStep.Xs σ Y) (1 : Field ℤ (SU N))) := fun x =>
    tsum_avg _ (fun σ Y => W.a (YMFlow.Lib.OneStep.Xs σ Y) ((σ.toSym : Sym ℤ).pull (V x)))
      (fun σ Y => W.a (YMFlow.Lib.OneStep.Xs σ Y) 1) (fun σ => summable_Xs W σ _) (fun σ => summable_Xs W σ _)
  have h1 : ∀ σ : PointSym, ∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ),
      W.a (YMFlow.Lib.OneStep.Xs σ Y) ((σ.toSym : Sym ℤ).pull (V x)) = torusSum W.a U := fun σ => by
    rw [sum_pull_eq W.a σ U]
    exact hsym _ U
  have h2 : ∀ σ : PointSym, ∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ),
      W.a (YMFlow.Lib.OneStep.Xs σ Y) (1 : Field ℤ (SU N)) = torusSum W.a (1 : Field (Torus L) (SU N)) := fun σ => by
    unfold torusSum
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [one_translate_periodic]
    exact (YMFlow.Lib.LatticeSym.setEquiv (inversePointSym σ)).tsum_eq (fun X => W.a X (1 : Field ℤ (SU N)))
  show ∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ), normalizeFamily W.a Y (V x) = _
  simp_rw [key]
  rw [← Finset.mul_sum]
  have hswap : ∑ x : Pt (Torus L), ∑ σ : PointSym,
      (∑' Y : Finset (Link ℤ), W.a (YMFlow.Lib.OneStep.Xs σ Y) ((σ.toSym : Sym ℤ).pull (V x)) -
        ∑' Y : Finset (Link ℤ), W.a (YMFlow.Lib.OneStep.Xs σ Y) (1 : Field ℤ (SU N))) =
      ∑ σ : PointSym, (∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ),
          W.a (YMFlow.Lib.OneStep.Xs σ Y) ((σ.toSym : Sym ℤ).pull (V x)) -
        ∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ), W.a (YMFlow.Lib.OneStep.Xs σ Y) (1 : Field ℤ (SU N))) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_sub_distrib]
  rw [hswap]
  simp_rw [h1, h2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_pointSym]
  field_simp

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped Matrix.Norms.Frobenius
variable {L : ℕ+} {j : ℕ}

/-- The links `f_i = e'_i - x'` of `ℤ⁴`. -/
def chl {es : Fin (j + 1) → Link (Torus L)} (e₁ : Link ℤ) (fs : FibreLifts es) (x' : Pt ℤ) :
    Fin (j + 1) → Link ℤ :=
  fun i => ((fs.links e₁ i).1 - x', (fs.links e₁ i).2)

/-- The torus links below the lifts. -/
theorem links_proj {es : Fin (j + 1) → Link (Torus L)} {e₁ : Link ℤ} (h₀ : projLink L e₁ = es 0)
    (fs : FibreLifts es) (i : Fin (j + 1)) : projLink L (fs.links e₁ i) = es i := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa [FibreLifts.links] using h₀
  · simpa [FibreLifts.links] using (fs k).2

theorem linkMap_chl {es : Fin (j + 1) → Link (Torus L)} {e₁ : Link ℤ}
    (h₀ : projLink L e₁ = es 0) (fs : FibreLifts es) (x' : Pt ℤ) (i : Fin (j + 1)) :
    YMFlow.Lib.SUChart.tau L (proj L x') (chl e₁ fs x' i) = es i := by
  rw [← links_proj h₀ fs i]
  unfold YMFlow.Lib.SUChart.tau chl projLink
  rw [Prod.ext_iff]
  refine ⟨?_, rfl⟩
  show proj L ((fs.links e₁ i).1 - x' + liftPt (proj L x')) = proj L (fs.links e₁ i).1
  rw [YMFlow.Lib.Misc.proj_add, proj_liftPt, YMFlow.Lib.Misc.proj_sub]
  abel

theorem chl_injective {es : Fin (j + 1) → Link (Torus L)} (e₁ : Link ℤ) :
    Function.Injective fun p : FibreLifts es × Pt ℤ => chl e₁ p.1 p.2 := by
  rintro ⟨fs, x⟩ ⟨gs, y⟩ h
  have h0 := congrFun h 0
  simp only [chl, FibreLifts.links, Fin.cons_zero, Prod.mk.injEq] at h0
  have hxy : x = y := sub_right_injective h0.1
  subst hxy
  have : fs = gs := by
    funext i
    have hi := congrFun h i.succ
    simp only [chl, FibreLifts.links, Fin.cons_succ, Prod.mk.injEq] at hi
    exact Subtype.ext (Prod.ext (sub_left_injective hi.1) hi.2)
  rw [this]

/-- The choices of a link `f_i` with `[f_i + x] = e_i`, for all `i`. -/
abbrev LiftsAll (L : ℕ+) (x : Pt (Torus L)) {l : ℕ} (es : Fin l → Link (Torus L)) :=
  ∀ i, {f : Link ℤ // YMFlow.Lib.SUChart.tau L x f = es i}

/-- The pairs `(fs, x')` above the point `x` of the torus. -/
abbrev Fib (L : ℕ+) {j : ℕ} (es : Fin (j + 1) → Link (Torus L)) (x : Pt (Torus L)) :=
  {p : FibreLifts es × Pt ℤ // proj L p.2 = x}

/-- `(fs, x') ↦ (e'_i - x')_i`. -/
def phiFib {es : Fin (j + 1) → Link (Torus L)} {e₁ : Link ℤ} (h₀ : projLink L e₁ = es 0)
    (x : Pt (Torus L)) (p : Fib L es x) : LiftsAll L x es :=
  fun i => ⟨chl e₁ p.1.1 p.1.2 i, by
    have h := linkMap_chl h₀ p.1.1 p.1.2 i
    rwa [p.2] at h⟩

theorem phiFib_injective {es : Fin (j + 1) → Link (Torus L)} {e₁ : Link ℤ}
    (h₀ : projLink L e₁ = es 0) (x : Pt (Torus L)) : Function.Injective (phiFib h₀ x) := by
  intro p q h
  apply Subtype.ext
  apply chl_injective e₁
  funext i
  exact congrArg Subtype.val (congrFun h i)

theorem phiFib_surjective {es : Fin (j + 1) → Link (Torus L)} {e₁ : Link ℤ}
    (h₀ : projLink L e₁ = es 0) (x : Pt (Torus L)) : Function.Surjective (phiFib h₀ x) := by
  intro f
  have h0 : YMFlow.Lib.SUChart.tau L x (f 0).1 = projLink L e₁ := by rw [h₀]; exact (f 0).2
  have h0' := Prod.ext_iff.1 h0
  have hdir : (f 0).1.2 = e₁.2 := h0'.2
  have hpt : proj L (f 0).1.1 + x = proj L e₁.1 := by
    have := h0'.1
    simpa [YMFlow.Lib.SUChart.tau, projLink, YMFlow.Lib.Misc.proj_add, proj_liftPt] using this
  set x' : Pt ℤ := e₁.1 - (f 0).1.1 with hx'
  have hx : proj L x' = x := by
    rw [hx', YMFlow.Lib.Misc.proj_sub, ← hpt]; abel
  have hf : ∀ i : Fin j, projLink L ((f i.succ).1.1 + x', (f i.succ).1.2) = es i.succ := by
    intro i
    have := (f i.succ).2
    refine Eq.trans ?_ this
    unfold YMFlow.Lib.SUChart.tau projLink
    rw [Prod.ext_iff]
    refine ⟨?_, rfl⟩
    show proj L ((f i.succ).1.1 + x') = proj L ((f i.succ).1.1 + liftPt x)
    rw [YMFlow.Lib.Misc.proj_add, YMFlow.Lib.Misc.proj_add, hx, proj_liftPt]
  let fs : FibreLifts es := fun i => ⟨((f i.succ).1.1 + x', (f i.succ).1.2), hf i⟩
  refine ⟨⟨(fs, x'), hx⟩, ?_⟩
  funext i
  apply Subtype.ext
  refine Fin.cases ?_ (fun k => ?_) i
  · show chl e₁ fs x' 0 = (f 0).1
    simp only [chl, FibreLifts.links, Fin.cons_zero, hx']
    rw [Prod.ext_iff]
    exact ⟨by simp, hdir.symm⟩
  · show chl e₁ fs x' k.succ = (f k.succ).1
    simp only [chl, FibreLifts.links, Fin.cons_succ, fs]
    simp

/-- The bijection above each point of the torus. -/
def fibEquiv {es : Fin (j + 1) → Link (Torus L)} {e₁ : Link ℤ} (h₀ : projLink L e₁ = es 0)
    (x : Pt (Torus L)) : Fib L es x ≃ LiftsAll L x es :=
  Equiv.ofBijective (phiFib h₀ x) ⟨phiFib_injective h₀ x, phiFib_surjective h₀ x⟩

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

variable {L : ℕ+} {j : ℕ} {es : Fin (j + 1) → Link (Torus L)}

/-- The pairs `(fs, x')` with all the links `e'_i - x'` in `X`. -/
def Sx (e₁ : Link ℤ) (X : Finset (Link ℤ)) : Set (FibreLifts es × Pt ℤ) :=
  {p | ∀ i, chl e₁ p.1 p.2 i ∈ X}

theorem finite_Sx (e₁ : Link ℤ) (X : Finset (Link ℤ)) : (Sx (es := es) e₁ X).Finite := by
  classical
  refine Set.Finite.of_finite_image (f := fun p : FibreLifts es × Pt ℤ => chl e₁ p.1 p.2) ?_
    ((chl_injective e₁).injOn)
  refine ((Fintype.piFinset (fun _ : Fin (j + 1) => X)).finite_toSet).subset ?_
  rintro _ ⟨p, hp, rfl⟩
  exact Fintype.mem_piFinset.2 hp

theorem card_Sx (e₁ : Link ℤ) (X : Finset (Link ℤ)) :
    (finite_Sx (es := es) e₁ X).toFinset.card ≤ X.card ^ (j + 1) := by
  classical
  have := Finset.card_le_card_of_injOn (s := (finite_Sx (es := es) e₁ X).toFinset)
    (t := Fintype.piFinset (fun _ : Fin (j + 1) => X))
    (fun p : FibreLifts es × Pt ℤ => chl e₁ p.1 p.2)
    (fun p hp => Fintype.mem_piFinset.2 fun i => (finite_Sx (es := es) e₁ X).mem_toFinset.1 hp i) ((chl_injective e₁).injOn)
  simpa [Fintype.card_piFinset] using this

open Classical in
theorem summable_of_count (e₁ : Link ℤ) {F : (FibreLifts es × Pt ℤ) × Finset (Link ℤ) → ℝ}
    (B : Finset (Link ℤ) → ℝ) (hB : ∀ X, 0 ≤ B X)
    (hF : ∀ p X, |F (p, X)| ≤ if p ∈ Sx e₁ X then B X else 0)
    (hs : Summable fun X : Finset (Link ℤ) => B X * (X.card : ℝ) ^ (j + 1)) :
    Summable fun q => |F q| := by
  classical
  have hF0 : ∀ p X, p ∉ Sx e₁ X → |F (p, X)| = 0 := fun p X hp => by
    have := hF p X
    rw [if_neg hp] at this
    exact le_antisymm this (abs_nonneg _)
  rw [← (Equiv.prodComm (Finset (Link ℤ)) (FibreLifts es × Pt ℤ)).summable_iff]
  refine (summable_prod_of_nonneg (fun q => abs_nonneg _)).2 ⟨fun X => ?_, ?_⟩
  · refine summable_of_hasFiniteSupport ((finite_Sx (es := es) e₁ X).subset ?_)
    intro p hp
    by_contra h
    exact hp (hF0 p X h)
  · refine Summable.of_nonneg_of_le (fun X => tsum_nonneg fun p => abs_nonneg _) (fun X => ?_) hs
    have hfin := finite_Sx (es := es) e₁ X
    simp only [Equiv.prodComm_apply, Prod.swap]
    rw [tsum_eq_sum (s := hfin.toFinset) (fun p hp => hF0 p X (by simpa using hp))]
    calc ∑ p ∈ hfin.toFinset, |F (p, X)| ≤ ∑ p ∈ hfin.toFinset, B X :=
          Finset.sum_le_sum fun p hp => by
            have := hF p X
            rwa [if_pos (by simpa using hp)] at this
      _ = hfin.toFinset.card * B X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (X.card : ℝ) ^ (j + 1) * B X :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_Sx (es := es) e₁ X) (hB X)
      _ = _ := mul_comm _ _

theorem tsum_fiber {G : FibreLifts es × Pt ℤ → ℝ} (hG : Summable G) :
    ∑' p, G p = ∑ x : Pt (Torus L), ∑' p : Fib L es x, G p.1 := by
  let π : FibreLifts es × Pt ℤ → Pt (Torus L) := fun p => proj L p.2
  let e := Equiv.sigmaFiberEquiv π
  have h1 : Summable (G ∘ e) := e.summable_iff.2 hG
  have h2 : ∀ x, Summable fun c : {p // π p = x} => G (e ⟨x, c⟩) :=
    fun x => hG.comp_injective Subtype.val_injective
  have h3 := Summable.tsum_sigma' (f := G ∘ e) h2 h1
  have h4 : ∑' p, G p = ∑' s : (Σ x, {p : FibreLifts es × Pt ℤ // π p = x}), G (e s) :=
    (e.tsum_eq G).symm
  rw [h4]
  refine h3.trans ?_
  have h5 : ∀ x : Pt (Torus L), ∑' c : {p : FibreLifts es × Pt ℤ // π p = x}, G (e ⟨x, c⟩) =
      ∑' p : Fib L es x, G p.1 := fun x => tsum_congr fun c => rfl
  have h6 : ∀ x : Pt (Torus L), ∑' c : {p : FibreLifts es × Pt ℤ // π p = x}, (G ∘ e) ⟨x, c⟩ =
      ∑' p : Fib L es x, G p.1 := h5
  simp only [h6]
  exact tsum_fintype _

open Classical in
/-- A sum over the lifts inside `X`, as a sum over the lifts above `x`, for a family which vanishes outside. -/
theorem sum_liftsIn_eq_tsum {e₁ : Link ℤ} (h₀ : projLink L e₁ = es 0) (x : Pt (Torus L))
    (X : Finset (Link ℤ)) (Θ : (Fin (j + 1) → Link ℤ) → ℝ)
    (hvan : ∀ f : Fin (j + 1) → Link ℤ, (∃ i, f i ∉ X) → Θ f = 0) :
    ∑ r : LiftsIn L x X es, Θ (fun i => (r i).1.1) =
      ∑' p : Fib L es x, Θ (chl e₁ p.1.1 p.1.2) := by
  have hfin : ∑ r : LiftsIn L x X es, Θ (fun i => (r i).1.1) =
      ∑' r : LiftsIn L x X es, Θ (fun i => (r i).1.1) := by rw [tsum_fintype]
  rw [hfin]
  let ι : LiftsIn L x X es → LiftsAll L x es := fun r i => ⟨(r i).1.1, (r i).2⟩
  have hι : Function.Injective ι := by
    intro r r' h
    funext i
    have := congrFun h i
    simp only [ι, Subtype.mk.injEq] at this
    exact Subtype.ext (Subtype.ext this)
  have h1 : ∑' r : LiftsIn L x X es, Θ (fun i => (ι r i).1) =
      ∑' f : LiftsAll L x es, Θ (fun i => (f i).1) := by
    refine hι.tsum_eq (f := fun f : LiftsAll L x es => Θ (fun i => (f i).1)) ?_
    intro f hf
    have : ∀ i, (f i).1 ∈ X := by
      by_contra h
      push Not at h
      exact hf (hvan _ h)
    exact ⟨fun i => ⟨⟨(f i).1, this i⟩, (f i).2⟩, rfl⟩
  rw [show (fun r : LiftsIn L x X es => Θ (fun i => (r i).1.1)) =
    fun r => Θ (fun i => (ι r i).1) from rfl, h1,
    ← (fibEquiv h₀ x).tsum_eq (fun f : LiftsAll L x es => Θ (fun i => (f i).1))]
  rfl

open Classical in
theorem reindex {e₁ : Link ℤ} (h₀ : projLink L e₁ = es 0)
    (Θ : Pt (Torus L) → (Fin (j + 1) → Link ℤ) → Finset (Link ℤ) → ℝ)
    (hvan : ∀ x f X, (∃ i, f i ∉ X) → Θ x f X = 0)
    (hsum : Summable fun q : (FibreLifts es × Pt ℤ) × Finset (Link ℤ) =>
      |Θ (proj L q.1.2) (chl e₁ q.1.1 q.1.2) q.2|) :
    ∑ x : Pt (Torus L), ∑' X, ∑ r : LiftsIn L x X es, Θ x (fun i => (r i).1.1) X =
      ∑' fs : FibreLifts es, ∑' t : Pt ℤ × Finset (Link ℤ),
        Θ (proj L t.1) (chl e₁ fs t.1) t.2 := by
  set H : (FibreLifts es × Pt ℤ) × Finset (Link ℤ) → ℝ :=
    fun q => Θ (proj L q.1.2) (chl e₁ q.1.1 q.1.2) q.2 with hHdef
  have hH : Summable H := hsum.of_abs
  have hG : Summable fun p : FibreLifts es × Pt ℤ => ∑' X, H (p, X) := hH.prod
  -- the right side
  have hR : ∑' fs : FibreLifts es, ∑' t : Pt ℤ × Finset (Link ℤ),
      Θ (proj L t.1) (chl e₁ fs t.1) t.2 = ∑' p : FibreLifts es × Pt ℤ, ∑' X, H (p, X) := by
    let E : FibreLifts es × (Pt ℤ × Finset (Link ℤ)) ≃ (FibreLifts es × Pt ℤ) × Finset (Link ℤ) :=
      (Equiv.prodAssoc _ _ _).symm
    have hF : Summable (H ∘ E) := E.summable_iff.2 hH
    rw [← hH.tsum_prod, ← E.tsum_eq H]
    exact (hF.tsum_prod' hF.prod_factor).symm
  rw [hR, tsum_fiber hG]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : ∀ X, ∑ r : LiftsIn L x X es, Θ x (fun i => (r i).1.1) X =
      ∑' p : Fib L es x, H (p.1, X) := by
    intro X
    rw [sum_liftsIn_eq_tsum h₀ x X (fun f => Θ x f X) (fun f hf => hvan x f X hf)]
    exact tsum_congr fun p => by simp only [hHdef]; rw [p.2]
  simp only [h1]
  have hu : Summable (Function.uncurry fun (X : Finset (Link ℤ)) (p : Fib L es x) => H (p.1, X)) :=
    hH.comp_injective (i := fun q : Finset (Link ℤ) × Fib L es x => (q.2.1, q.1)) (by
      rintro ⟨X, p⟩ ⟨X', p'⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 (Subtype.ext h.1))
  exact (hu.tsum_comm).symm

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal
open YMFlow
variable {N : ℕ}

theorem realizes_torusDecompOf {L : ℕ+} (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (κ s : ℝ)
    (f : Field (Torus L) (Lie N) → ℝ)
    (hf : ∀ A, f A = ∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ),
      κ * torusTerm (a Y) x (expField (s • A)))
    (hfin : ∀ A : Field (Torus L) (Lie N),
      ∑' i : Pt (Torus L) × Finset (Link ℤ),
        ENNReal.ofReal |κ * torusTerm (a i.2) i.1 (expField (s • A))| ≠ ⊤) :
    (torusDecompOf L a κ s).RealizesOn Set.univ f := by
  intro A _
  have hs : Summable (fun i : Pt (Torus L) × Finset (Link ℤ) =>
      |κ * torusTerm (a i.2) i.1 (expField (s • A))|) := by
    have := ENNReal.summable_toReal (hfin A)
    simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using this
  refine ⟨hs, ?_⟩
  have hs' : Summable (fun i : Pt (Torus L) × Finset (Link ℤ) =>
      κ * torusTerm (a i.2) i.1 (expField (s • A))) := hs.of_abs
  have h2 : f A = ∑' b : Pt (Torus L) × Finset (Link ℤ),
      κ * torusTerm (a b.2) b.1 (expField (s • A)) := by
    rw [hf A, hs'.tsum_prod, tsum_fintype]
  rw [h2]
  exact hs'.hasSum

theorem onTorus_eq {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {L : ℕ+} (lam : ℝ)
    (A : Field (Torus L) (Lie N)) :
    W.onTorus (expField (lam • A)) = ∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ),
      1 * torusTerm (W.a Y) x (expField (lam • A)) := by
  simp only [one_mul]
  rfl

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow

/-- The sign of the `n`-th link of a plaquette in the curl. -/
def sgn (n : Fin 4) : ℝ := ![1, 1, -1, -1] n

theorem curl_unitField_sgn (l : Link ℤ) (q : Plaq ℤ) :
    curl (unitField l) q = ∑ n : Fin 4, sgn n * (if q.links n = l then 1 else 0) := by
  rw [YMFlow.Lib.OneStep.curl_unitField_eq, Fin.sum_univ_four]
  simp only [sgn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The Fourier coefficient of the curl of a unit field at the direction `i'`. -/
def Wq (k : Dir → ℝ) (i' : Dir) (q : Plaq ℤ) : ℂ :=
  ∑ n : Fin 4, (sgn n : ℂ) * (if (q.links n).2 = i' then ewave k (q.links n).1 else 0)

theorem tsum_curl_ewave (k : Dir → ℝ) (i' : Dir) (q : Plaq ℤ) :
    ∑' z : Pt ℤ, ((curl (unitField (z, i')) q : ℝ) : ℂ) * ewave k z = Wq k i' q := by
  have h1 : ∀ z : Pt ℤ, ((curl (unitField (z, i')) q : ℝ) : ℂ) * ewave k z =
      ∑ n : Fin 4, (sgn n : ℂ) * (if q.links n = (z, i') then ewave k z else 0) := fun z => by
    rw [curl_unitField_sgn]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  simp only [h1]
  rw [Summable.tsum_finsetSum fun n _ => summable_of_ne_finset_zero
    (s := {(q.links n).1}) fun z hz => by
      rw [if_neg, mul_zero]
      intro h
      exact hz (by rw [Finset.mem_singleton]; exact (congrArg Prod.fst h).symm)]
  unfold Wq
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [tsum_mul_left]
  congr 1
  rw [tsum_eq_single (q.links n).1]
  · by_cases h : (q.links n).2 = i'
    · rw [if_pos h, if_pos (show q.links n = ((q.links n).1, i') from Prod.ext rfl h)]
    · rw [if_neg h, if_neg]
      intro h'; exact h (congrArg Prod.snd h')
  · intro z hz
    rw [if_neg]
    intro h
    exact hz (congrArg Prod.fst h).symm

theorem summable_curl_ewave (k : Dir → ℝ) (i' : Dir) (q : Plaq ℤ) (a : ℂ) :
    Summable fun z : Pt ℤ => a * (((curl (unitField (z, i')) q : ℝ) : ℂ) * ewave k z) := by
  refine summable_of_ne_finset_zero (s := (YMFlow.Lib.OneStep.linkOf q).image Prod.fst) fun z hz => ?_
  rw [YMFlow.Lib.OneStep.curl_unitField_of_not_mem _ _ (fun h => hz (Finset.mem_image.2 ⟨_, h, rfl⟩))]
  simp

theorem symbolK_curl_sum (k : Dir → ℝ) (i i' : Dir) :
    curlKern.symbolK k i i' =
      ∑ q ∈ plaqAround {((0 : Pt ℤ), i)}, ((curl (unitField ((0 : Pt ℤ), i)) q : ℝ) : ℂ) *
        Wq k i' q := by
  unfold Kern.symbolK
  simp only [Matrix.of_apply, exp_I_sum_eq_ewave]
  have h1 : ∀ z : Pt ℤ, ((curlKern ((0 : Pt ℤ), i) (z, i') : ℝ) : ℂ) * ewave k z =
      ∑ q ∈ plaqAround {((0 : Pt ℤ), i)}, ((curl (unitField ((0 : Pt ℤ), i)) q : ℝ) : ℂ) *
        (((curl (unitField (z, i')) q : ℝ) : ℂ) * ewave k z) := fun z => by
    unfold curlKern
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  simp only [h1]
  rw [Summable.tsum_finsetSum fun q _ => summable_curl_ewave k i' q _]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [tsum_mul_left, tsum_curl_ewave]

/-- The base point of the plaquette `(y, ab)` whose `m`-th link is `(0, i)`. -/
def yfun (m : Fin 4) (ab : YMFlow.Lib.OneStep.PI) : Pt ℤ := ![0, -unit ab.1.1, -unit ab.1.2, 0] m

/-- The direction of the `m`-th link of the plaquette of type `ab`. -/
def dfun (m : Fin 4) (ab : YMFlow.Lib.OneStep.PI) : Dir := ![ab.1.1, ab.1.2, ab.1.1, ab.1.2] m

theorem links_eq_iff (m : Fin 4) (ab : YMFlow.Lib.OneStep.PI) (i : Dir) (y : Pt ℤ) :
    (Plaq.links ((y, ab) : Plaq ℤ) m = ((0 : Pt ℤ), i)) ↔ y = yfun m ab ∧ dfun m ab = i := by
  fin_cases m <;> simp [Plaq.links, yfun, dfun, Prod.ext_iff, add_eq_zero_iff_eq_neg]

theorem tsum_ite_links (m : Fin 4) (ab : YMFlow.Lib.OneStep.PI) (i : Dir) (f : Pt ℤ → ℂ) :
    ∑' y : Pt ℤ, (if Plaq.links ((y, ab) : Plaq ℤ) m = ((0 : Pt ℤ), i) then f y else 0) =
      if dfun m ab = i then f (yfun m ab) else 0 := by
  simp only [links_eq_iff]
  by_cases h : dfun m ab = i
  · rw [if_pos h, tsum_eq_single (yfun m ab)]
    · simp [h]
    · intro y hy; simp [hy]
  · simp [h]

theorem symbolK_curl_pi (k : Dir → ℝ) (i i' : Dir) :
    curlKern.symbolK k i i' = ∑ ab : YMFlow.Lib.OneStep.PI, ∑ m : Fin 4, (sgn m : ℂ) *
      (if dfun m ab = i then Wq k i' (yfun m ab, ab) else 0) := by
  rw [symbolK_curl_sum]
  set g : Plaq ℤ → ℂ := fun q => ((curl (unitField ((0 : Pt ℤ), i)) q : ℝ) : ℂ) * Wq k i' q with hg
  have hz : ∀ q ∉ plaqAround {((0 : Pt ℤ), i)}, g q = 0 := fun q hq => by
    simp [hg, curl_unitField_eq_zero hq]
  have hs : Summable g := summable_of_ne_finset_zero hz
  have e0 : ∑' q : Plaq ℤ, g q = ∑ q ∈ plaqAround {((0 : Pt ℤ), i)}, g q := tsum_eq_sum hz
  rw [← e0]
  have h1 : ∑' q : Pt ℤ × YMFlow.Lib.OneStep.PI, g q = ∑' ij : YMFlow.Lib.OneStep.PI, ∑' x : Pt ℤ, g (x, ij) := by
    rw [← (Equiv.prodComm YMFlow.Lib.OneStep.PI (Pt ℤ)).tsum_eq]
    exact Summable.tsum_prod ((Equiv.prodComm YMFlow.Lib.OneStep.PI (Pt ℤ)).summable_iff.2 hs :)
  rw [show (∑' q : Plaq ℤ, g q) = ∑' q : Pt ℤ × YMFlow.Lib.OneStep.PI, g q from rfl, h1, tsum_fintype]
  refine Finset.sum_congr rfl fun ab _ => ?_
  have h2 : ∀ y : Pt ℤ, g (y, ab) = ∑ m : Fin 4, (sgn m : ℂ) *
      (if Plaq.links ((y, ab) : Plaq ℤ) m = ((0 : Pt ℤ), i) then Wq k i' (y, ab) else 0) :=
    fun y => by
      simp only [hg, curl_unitField_sgn]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> simp
  simp only [h2]
  rw [Summable.tsum_finsetSum fun m _ => summable_of_ne_finset_zero (s := {yfun m ab})
    fun y hy => by
      rw [if_neg, mul_zero]
      intro h
      exact hy (by rw [Finset.mem_singleton]; exact ((links_eq_iff m ab i y).1 h).1)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [tsum_mul_left, tsum_ite_links m ab i (fun y => Wq k i' (y, ab))]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal
variable {N : ℕ} {L : ℕ+} {c : ℝ} {Cj : ℕ → ℝ}

theorem abs_norm_form {l : ℕ} (a : Lie N [×l]→L[ℝ] ℝ) : |‖a‖| = ‖a‖ := abs_of_nonneg (norm_nonneg a)

theorem norm_derivForm_le_w (W : LocalTerms N c Cj) (X : Finset (Link ℤ)) {l : ℕ}
    (f : Fin l → Link ℤ) : ‖derivForm (W.a X) X l f‖ ≤ (cNorm (W.a X) X l).toReal :=
  ((YMFlow.Lib.Torus.norm_derivForm_le _ X _ f)).trans (YMFlow.Lib.Taylor.norm_derivX_le_cNorm_PerRule (YMFlow.Lib.OneStep.cNorm_ne_top W X l) _ le_rfl)

theorem summable_normForm (W : LocalTerms N c Cj) {j : ℕ} {es : Fin (j + 1) → Link (Torus L)}
    (e₁ : Link ℤ) :
    Summable fun q : (FibreLifts es × Pt ℤ) × Finset (Link ℤ) =>
      |‖derivForm (W.a q.2) q.2 (j + 1) (chl e₁ q.1.1 q.1.2)‖| := by
  classical
  refine summable_of_count e₁ (fun X => (cNorm (W.a X) X (j + 1)).toReal)
    (fun X => ENNReal.toReal_nonneg) (fun p X => ?_) ?_
  · by_cases hp : p ∈ Sx e₁ X
    · rw [if_pos hp]; rw [abs_norm_form]; exact norm_derivForm_le_w W X _
    · rw [if_neg hp]
      have : ∃ i, chl e₁ p.1 p.2 i ∉ X := by
        by_contra h
        push Not at h
        exact hp h
      show |‖derivForm (W.a X) X (j + 1) (chl e₁ p.1 p.2)‖| ≤ 0
      rw [YMFlow.Lib.Laplace.derivForm_vanish _ X _ this, YMFlow.Lib.Laplace.norm_form_zero, abs_zero]
  · exact YMFlow.Lib.Graphs.summable_card_weight W (j + 1) (j + 1)

theorem summable_valForm (W : LocalTerms N c Cj) {j : ℕ} {es : Fin (j + 1) → Link (Torus L)}
    (e₁ : Link ℤ) (Xs : Fin (j + 1) → Lie N) :
    Summable fun q : (FibreLifts es × Pt ℤ) × Finset (Link ℤ) =>
      |derivForm (W.a q.2) q.2 (j + 1) (chl e₁ q.1.1 q.1.2) Xs| := by
  classical
  refine summable_of_count e₁ (fun X => (cNorm (W.a X) X (j + 1)).toReal * ∏ i, ‖Xs i‖)
    (fun X => mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    (fun p X => ?_) ?_
  · by_cases hp : p ∈ Sx e₁ X
    · rw [if_pos hp, ← Real.norm_eq_abs]
      exact (ContinuousMultilinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_derivForm_le_w W X _)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    · rw [if_neg hp]
      have : ∃ i, chl e₁ p.1 p.2 i ∉ X := by
        by_contra h
        push Not at h
        exact hp h
      simp [YMFlow.Lib.Laplace.derivForm_vanish _ X _ this]
  · have := (YMFlow.Lib.Graphs.summable_card_weight W (j + 1) (j + 1)).mul_right (∏ i, ‖Xs i‖)
    refine this.congr fun X => ?_
    ring

theorem cover_form (W : LocalTerms N c Cj) {j : ℕ} {es : Fin (j + 1) → Link (Torus L)} (e₁ : Link ℤ)
    (fs : FibreLifts es) (t : Pt ℤ × Finset (Link ℤ)) :
    derivForm (fun U => W.a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) (j + 1) (fs.links e₁) =
      derivForm (W.a t.2) t.2 (j + 1) (chl e₁ fs t.1) :=
  derivForm_shift (W.a t.2) t.2 (W.dep t.2) (W.smooth t.2) t.1 _

theorem summable_cover_norm (W : LocalTerms N c Cj) {j : ℕ} {es : Fin (j + 1) → Link (Torus L)}
    (e₁ : Link ℤ) :
    Summable fun u : FibreLifts es × (Pt ℤ × Finset (Link ℤ)) =>
      ‖derivForm (W.a u.2.2) u.2.2 (j + 1) (chl e₁ u.1 u.2.1)‖ := by
  have h := (Equiv.prodAssoc (FibreLifts es) (Pt ℤ) (Finset (Link ℤ))).symm.summable_iff.2
    (summable_normForm W (es := es) e₁)
  exact h.congr fun u => abs_norm_form _

theorem part_iii (W : LocalTerms N c Cj) {j : ℕ} {es : Fin (j + 1) → Link (Torus L)} (e₁ : Link ℤ)
    (fs : FibreLifts es) : CoverFormSummable W.a (j + 1) (fs.links e₁) := by
  unfold CoverFormSummable
  simp only [cover_form]
  exact (summable_cover_norm W e₁).prod_factor fs

theorem norm_tsum_apply_le {ι : Type*} {l : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ι → ContinuousMultilinearMap ℝ (fun _ : Fin l => E) ℝ) (hD : Summable fun t => ‖D t‖)
    (m : Fin l → E) : ‖(∑' t, D t) m‖ ≤ (∑' t, ‖D t‖) * ∏ i, ‖m i‖ :=
  (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hD) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

theorem part_iv (W : LocalTerms N c Cj) {j : ℕ} {es : Fin (j + 1) → Link (Torus L)} (e₁ : Link ℤ)
    (Xs : Fin (j + 1) → Lie N) :
    Summable (fun fs : FibreLifts es =>
      |coverForm W.a (j + 1) (Nat.le_add_left 1 j) (fs.links e₁) Xs|) := by
  have hs := (summable_cover_norm W (es := es) e₁).prod.mul_right (∏ i, ‖Xs i‖)
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun fs => ?_) hs
  have h3 := part_iii W e₁ fs
  unfold CoverFormSummable at h3
  have h5 := norm_tsum_apply_le (fun t : Pt ℤ × Finset (Link ℤ) =>
    derivForm (fun U => W.a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) (j + 1) (fs.links e₁)) h3 Xs
  simp only [cover_form] at h5
  rw [← Real.norm_eq_abs]
  unfold coverForm
  simp only [cover_form]
  exact h5

theorem part_v (W : LocalTerms N c Cj) {j : ℕ} {es : Fin (j + 1) → Link (Torus L)} (e₁ : Link ℤ)
    (h₀ : projLink L e₁ = es 0) (Xs : Fin (j + 1) → Lie N) :
    derivX (torusSum (L := L) W.a) (UL L) 1 (j + 1) (fun i p => atLink (es i) (Xs i) p.1) =
      ∑' fs : FibreLifts es, coverForm W.a (j + 1) (Nat.le_add_left 1 j) (fs.links e₁) Xs := by
  classical
  rw [derivX_torusSum]
  have h1 : ∀ x : Pt (Torus L), ∀ X, derivX (tTerm W.a L x X) (UL L) 1 (j + 1)
      (fun i p => atLink (es i) (Xs i) p.1) =
        ∑ r : LiftsIn L x X es, derivForm (W.a X) X (j + 1) (fun i => (r i).1.1) Xs := fun x X =>
    derivX_tTerm_flat W.a X (W.dep X) x es Xs (W.smooth X)
  simp only [h1]
  rw [reindex h₀ (fun _ f X => derivForm (W.a X) X (j + 1) f Xs)
    (fun x f X h => by simp only [YMFlow.Lib.Laplace.derivForm_vanish _ X f h]; rfl) (summable_valForm W e₁ Xs)]
  refine tsum_congr fun fs => ?_
  unfold coverForm
  rw [YMFlow.Lib.Laplace.tsum_apply_eq _ (part_iii W e₁ fs) Xs]
  simp only [cover_form]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow

theorem ewave_ne_zero (k : Dir → ℝ) (x : Pt ℤ) : ewave k x ≠ 0 := by
  intro h
  have := norm_ewave k x
  rw [h] at this
  simp at this

theorem ewave_neg (k : Dir → ℝ) (x : Pt ℤ) : ewave k (-x) = (ewave k x)⁻¹ := by
  have h := ewave_add k x (-x)
  rw [add_neg_cancel, YMFlow.Lib.OneStep.ewave_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem ewave_unit (k : Dir → ℝ) (a : Dir) :
    ewave k (unit a) = Complex.exp (Complex.I * (k a : ℂ)) := by
  unfold ewave kdot
  congr 1
  rw [mul_comm]
  congr 1
  simp [unit, Pi.single_apply]

theorem star_hvec' (k : Dir → ℝ) (a : Dir) : star (hvec k a) = (ewave k (unit a))⁻¹ - 1 := by
  rw [YMFlow.Lib.Misc.hvec_eq, star_sub, star_one, ← ewave_neg]
  congr 1
  unfold ewave
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [kdot, unit, Pi.single_apply]

theorem normSq_hvec' (k : Dir → ℝ) (a : Dir) :
    ((Complex.normSq (hvec k a) : ℝ) : ℂ) = hvec k a * star (hvec k a) := by
  rw [Complex.star_def, Complex.mul_conj]

theorem sum_PI (G : Dir × Dir → ℂ) :
    ∑ ab : YMFlow.Lib.OneStep.PI, G ab.1 = ∑ a : Dir, ∑ b : Dir, if a < b then G (a, b) else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun ij : Dir × Dir => ij.1 < ij.2)
    (by simp) G, Finset.sum_filter, Fintype.sum_prod_type]

/-- The Fourier coefficient of the four links of the plaquette of type `(a,b)` at `y`. -/
def Wexp (k : Dir → ℝ) (i' a b : Dir) (y : Pt ℤ) : ℂ :=
  (if a = i' then ewave k y else 0) + (if b = i' then ewave k (y + unit a) else 0) -
    (if a = i' then ewave k (y + unit b) else 0) - (if b = i' then ewave k y else 0)

theorem Wq_eq (k : Dir → ℝ) (i' : Dir) (y : Pt ℤ) (ab : YMFlow.Lib.OneStep.PI) :
    Wq k i' (y, ab) = Wexp k i' ab.1.1 ab.1.2 y := by
  unfold Wq Wexp
  rw [Fin.sum_univ_four]
  simp only [sgn, Plaq.links, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

/-- The summand of the symbol for the plaquette type `(a,b)`. -/
def Gf (k : Dir → ℝ) (i i' : Dir) (ab : Dir × Dir) : ℂ :=
  (if ab.1 = i then Wexp k i' ab.1 ab.2 0 else 0) +
    (if ab.2 = i then Wexp k i' ab.1 ab.2 (-unit ab.1) else 0) -
    (if ab.1 = i then Wexp k i' ab.1 ab.2 (-unit ab.2) else 0) -
    (if ab.2 = i then Wexp k i' ab.1 ab.2 0 else 0)

end YMFlow.Lib.Torus
