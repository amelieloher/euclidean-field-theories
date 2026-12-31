module

public import YMFlow.M2.Proofs.FixedField.P1.TWard2
public import YMFlow.M2.Proofs.FixedField.P1.Lcoeff
public import YMFlow.M2.Proofs.FixedField.P1.Ward
public import YMFlow.M2.Proofs.FixedField.S4.TzLim
public import YMFlow.M2.Proofs.FixedField.S1.LSmoothA
public import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Torus.XM1

/-!
# l.fixedfield (i), helper: the Ward identity of `ℓ` on `ℤ⁴`

`ward_of_lam`: a form of degree two whose summation-by-parts coefficients `λ` vanish satisfies the Ward
identity on finitely supported fields. `lam_ell_zero`: the coefficients of `D²ℓ(0)`,
`ℓ(V) = -½ Σ_a log 𝒞(V)(p_a, p_a)`, vanish: they are the limits (x.critcoeff `Compare`, `L_c → ∞`) of the
torus coefficients, which vanish by the torus Ward identity (`torus_lam_zero`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P1

open YMFlow.M2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem fin2_update0 (v v' w : Link ℤ →₀ Lie N) : Function.update ![v', w] 0 v = ![v, w] := by
  funext i; fin_cases i <;> simp

theorem fin2_update1 (v w w' : Link ℤ →₀ Lie N) : Function.update ![v, w'] 1 w = ![v, w] := by
  funext i; fin_cases i <;> simp

theorem evalFin_single_two (D : Form N 2) (a b : Link ℤ) (Z Y : Lie N) :
    D.evalFin ![Finsupp.single a Z, Finsupp.single b Y] = D ![a, b] ![Z, Y] := by
  have h := D.evalFin_single ![a, b] ![Z, Y]
  convert h using 2
  funext i; fin_cases i <;> rfl

theorem gradFin_single (x : Pt ℤ) (Z : Lie N) :
    gradFin (Finsupp.single x Z) =
      ∑ i : Dir, (Finsupp.single ((x - unit i, i) : Link ℤ) Z - Finsupp.single ((x, i) : Link ℤ) Z) := by
  ext e
  obtain ⟨w, j⟩ := e
  simp only [gradFin_apply, grad, Link.tgt, Finsupp.finsetSum_apply, Finsupp.coe_sub, Pi.sub_apply,
    Finsupp.single_apply, Prod.mk.injEq, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp),
    Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
  simp [sub_eq_iff_eq_add]

/-- **The Ward identity from the summation-by-parts coefficients.** -/
theorem ward_of_lam (D : Form N 2)
    (h : ∀ (x : Pt ℤ) (Z : Lie N) (e' : Link ℤ) (Y : Lie N), lamW D e' Y x Z = 0)
    (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N) : D.evalFin ![gradFin φ, A] = 0 := by
  classical
  have hA : A = ∑ e' ∈ A.support, Finsupp.single e' (A e') := (Finsupp.sum_single A).symm
  have hφ : φ = ∑ x ∈ φ.support, Finsupp.single x (φ x) := (Finsupp.sum_single φ).symm
  rw [← fin2_update1 (gradFin φ) A 0, hA, YMFlow.Lib.Gaussian.evalFin_update_sum]
  refine Finset.sum_eq_zero fun e' _ => ?_
  rw [fin2_update1, ← fin2_update0 _ 0 _, hφ, YMFlow.Lib.Torus.gradFin_sum, YMFlow.Lib.Gaussian.evalFin_update_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [gradFin_single, YMFlow.Lib.Gaussian.evalFin_update_sum]
  have h1 : ∀ i : Dir, D.evalFin (Function.update ![0, Finsupp.single e' (A e')] 0
      (Finsupp.single ((x - unit i, i) : Link ℤ) (φ x) - Finsupp.single ((x, i) : Link ℤ) (φ x))) =
      D ![(x - unit i, i), e'] ![φ x, A e'] - D ![(x, i), e'] ![φ x, A e'] := by
    intro i
    rw [YMFlow.Lib.Gaussian.evalFin_update_sub, fin2_update0, fin2_update0, evalFin_single_two,
      evalFin_single_two]
  simp only [h1]
  exact h x (φ x) e' (A e')

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {r r' : ℝ}
  {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}

theorem eventually_half_ge (d : ℕ) : ∀ᶠ Lc : ℕ+ in atTop, (d : ℝ) ≤ (Lc : ℝ) / 2 := by
  refine Filter.eventually_atTop.2 ⟨⟨2 * d + 1, by omega⟩, fun b hb => ?_⟩
  have h1 : 2 * d + 1 ≤ (b : ℕ) := hb
  have h2 : ((2 * d + 1 : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  linarith

/-- One entry of `D²log 𝒞` on the torus converges to the entry on `ℤ⁴`. -/
theorem tendsto_entry (hr' : 0 < r')
    (hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K (W 0) r r' n c₁ C₁)
    (hfam : IsCritFamZ K (W 0) r r' Ustar Cst Lst) (FI : S2.FreeIx K.b N) {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hCmp : CritCoeff.Compare K (W 0) r r' 2 C₂)
    (UT : (Lc : ℕ+) → Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (hUT : ∀ Lc, IsCritFamT K (W 0) r r' (UT Lc))
    (hsmT : ∀ (Lc : ℕ+) (a : FreeIdx K.b N), SmoothSlicesAt 2 (entT K (W 0) (UT Lc) (sT K Lc a)) 0)
    (a : FreeIdx K.b N) (l e' : Link ℤ) (Z Y : Lie N) :
    Tendsto (fun Lc : ℕ+ => dirDeriv (entT K (W 0) (UT Lc) (sT K Lc a)) 0
        ![projLink Lc l, projLink Lc e'] ![Z, Y]) atTop
      (𝓝 (dirDeriv (coarseChart (fun V => Lst V (FI.e (0, a)) (FI.e (0, a))) 1) 0 ![l, e'] ![Z, Y])) := by
  have hpr : ∀ Lc : ℕ+, (fun j => projLink Lc (![l, e'] j)) = ![projLink Lc l, projLink Lc e'] :=
    fun Lc => by funext j; fin_cases j <;> rfl
  have hs : ∀ Lc : ℕ+, (sT K Lc a).1 = (projLink (K.fineSide Lc) (FI.e (0, a)).1.1, (FI.e (0, a)).1.2) :=
    fun Lc => by rw [FI.link 0 a]; rfl
  have h := S4.tendsto_of_unit (coarseChart (fun V => Lst V (FI.e (0, a)) (FI.e (0, a))) 1)
    (fun Lc => entT K (W 0) (UT Lc) (sT K Lc a)) ![l, e'] ![Z, Y] hC₂ (smooth_Lst hr' hBZ hfam _ 2)
    (Eventually.of_forall fun Lc => hsmT Lc a) (by
      filter_upwards [eventually_half_ge (ptDiam (Fin.append ![cellZ K.b (FI.e (0, a)).1.1.1,
        cellZ K.b (FI.e (0, a)).1.1.1] fun i => (![l, e'] i).1))] with Lc hLc Ys' hYs'
      exact ((hCmp Ustar Cst Lst hfam Lc (K.fineSide Lc) rfl (UT Lc) (hUT Lc) ![l, e'] Ys' hYs').2
        (FI.e (0, a)) (FI.e (0, a)) (sT K Lc a) (sT K Lc a) (hs Lc) (hs Lc) hLc).2.2)
  simpa only [hpr] using h

/-- **The summation-by-parts coefficients of `D²ℓ(0)` vanish.** -/
theorem lam_ell_zero (hN : 0 < N) (H : HaarChart N) (hBF : CritField.Body K (W 0) r r')
    (hBC : CritCoeff.Body K (W 0) r r') (hr : 0 < r) (hr' : 0 < r') (hr8 : 8 * r ≤ K.δ₀)
    (hcrit : ∀ r₁, 0 < r₁ → r₁ ≤ r → ∃ s, 0 < s ∧ ∀ r'₁, 0 < r'₁ → r'₁ ≤ s → CritField.Body K (W 0) r₁ r'₁)
    (hfam : IsCritFamZ K (W 0) r r' Ustar Cst Lst) (FI : S2.FreeIx K.b N)
    (x : Pt ℤ) (Z : Lie N) (e' : Link ℤ) (Y : Lie N) :
    lamW (ddForm (coarseChart (ellF FI Lst) 1) 2) e' Y x Z = 0 := by
  obtain ⟨-, hBnd, hCmpAll, -⟩ := hBC
  have hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K (W 0) r r' n c₁ C₁ := fun n => by
    obtain ⟨c₁, C₁, h1, h2, -⟩ := hBnd n
    exact ⟨c₁, C₁, h1, h2⟩
  obtain ⟨c₁, C₁, -, -, hBT⟩ := hBnd 2
  obtain ⟨C₂, hC₂, hCmp⟩ := hCmpAll 2
  obtain ⟨cH, -, hUT⟩ := S1.critT_of_body hr' hBF
  choose UT hUT using hUT
  have hsmT : ∀ (Lc : ℕ+) (a : FreeIdx K.b N), SmoothSlicesAt 2 (entT K (W 0) (UT Lc) (sT K Lc a)) 0 :=
    fun Lc a => ((hBT Lc (K.fineSide Lc) rfl (UT Lc) (hUT Lc).crit 1 (S4.abs_one_lt_T hN hr')).2
      (sT K Lc a) (sT K Lc a)).2.2.1
  have hτ := fun Lc : ℕ+ => torus_lam_zero (Lc := Lc) hN H hBF hr hr' hr8 hcrit (hUT Lc).crit
    (fun a => S1.contDiffAt_of_slices (hsmT Lc a)) x e' Z Y
  have ht := fun (i : Dir) (l : Link ℤ) => tendsto_finsetSum (Finset.univ : Finset (FreeIdx K.b N))
    fun a _ => tendsto_entry hr' hBZ hfam FI hC₂ hCmp UT (fun Lc => (hUT Lc).crit) hsmT a l e' Z Y
  have hlim := tendsto_finsetSum (Finset.univ : Finset Dir) fun i _ =>
    ((ht i (x - unit i, i)).const_mul (-(1 / 2) : ℝ)).sub ((ht i (x, i)).const_mul (-(1 / 2) : ℝ))
  have h0 := tendsto_nhds_unique (Tendsto.congr hτ hlim) tendsto_const_nhds
  unfold lamW
  simp only [ddForm_apply (smooth_ellB hr' hBZ hfam FI 2), dirDeriv_ellB hr' hBZ hfam FI]
  exact h0

/-- **The Ward identity of `D²ℓ(0)`.** -/
theorem ward_ell (hN : 0 < N) (H : HaarChart N) (hBF : CritField.Body K (W 0) r r')
    (hBC : CritCoeff.Body K (W 0) r r') (hr : 0 < r) (hr' : 0 < r') (hr8 : 8 * r ≤ K.δ₀)
    (hcrit : ∀ r₁, 0 < r₁ → r₁ ≤ r → ∃ s, 0 < s ∧ ∀ r'₁, 0 < r'₁ → r'₁ ≤ s → CritField.Body K (W 0) r₁ r'₁)
    (hfam : IsCritFamZ K (W 0) r r' Ustar Cst Lst) (FI : S2.FreeIx K.b N)
    (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N) :
    (ddForm (coarseChart (ellF FI Lst) 1) 2).evalFin ![gradFin φ, A] = 0 :=
  ward_of_lam _ (fun x Z e' Y => lam_ell_zero hN H hBF hBC hr hr' hr8 hcrit hfam FI x Z e' Y) φ A

end YMFlow.M2.Proofs.FixedField.P1
