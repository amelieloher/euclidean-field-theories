module

public import YMFlow.M2.Proofs.FixedField.S4.Cmp
public import YMFlow.M2.Proofs.FixedField.S4.TorDer
public import YMFlow.M2.Proofs.FixedField.S3.Tins

/-!
# l.fixedfield, helper: the slice derivatives of `T^L` converge to those of `T`

`T(V) = Tz(U_*(V), V, 𝒞(V) ∘ πT)` on `ℤ⁴` and `TL(V)` on the tori are, for `B` with small entries, the same smooth
`TzL` of the coordinates `⟨u_α, log U_*(e^B)_l⟩` (`l` in the boxes), `⟨u_α, B_f⟩` (`f` coarse) and the entries of
`𝒞(e^B)` (`repZ`, `repT`). The coordinates of `T^L` and their slice derivatives converge to those of `T`
(x.critcoeff `Compare`, scaled to all directions by `tendsto_of_unit`; the coarse coordinates are equal for `L_c`
large), so the slice derivatives converge (`tz_lim`, from `slice_tendsto`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

open YMFlow.Lib.SUChart (absSU_expSU_le exists_absSU_expSU_lt expSU_zero' logSU_one)
open YMFlow.Lib.Taylor (Gα abs_one_lt cf decay_cf expMul_one_apply)

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow S1 S2 S3

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## Generalities -/

/-- `⟨u_α, B_g⟩` on a torus. -/
def cfT {Lc : ℕ+} (g : Link (Torus Lc)) (α : LieIdx N) (B : Field (Torus Lc) (Lie N)) : ℝ :=
  inner ℝ (lieBasis N α) (B g)

theorem dirDeriv_zero_ord {R : Type} [CommRing R] [DecidableEq R] (F : Field R (Lie N) → ℝ)
    (es : Fin 0 → Link R) (Xs : Fin 0 → Lie N) : dirDeriv F 0 es Xs = F 0 := by
  simp [dirDeriv]

theorem cfT_smooth {Lc : ℕ+} (g : Link (Torus Lc)) (α : LieIdx N) (k : ℕ) : SmoothSlicesAt k (cfT g α) 0 := by
  intro m es Xs
  have h : (fun t : Fin m → ℝ => cfT g α (0 + ∑ i, t i • atLink (es i) (Xs i))) =
      fun t => ∑ i, t i * inner ℝ (lieBasis N α) (atLink (es i) (Xs i) g) := by
    funext t
    simp [cfT, Finset.sum_apply, inner_sum, inner_smul_right]
  rw [h]
  exact (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul contDiff_const).contDiffAt

theorem proj_eq_eventually (e e' : Link ℤ) :
    ∀ᶠ Lc : ℕ+ in atTop, (projLink Lc e = projLink Lc e' ↔ e = e') := by
  set M : ℕ := ∑ j, (e.1 j - e'.1 j).natAbs
  filter_upwards [eventually_ge_atTop (⟨M + 1, by omega⟩ : ℕ+)] with Lc hL
  refine ⟨fun h => projLink_inj h fun j => ?_, fun h => h ▸ rfl⟩
  have hj : (e.1 j - e'.1 j).natAbs ≤ M :=
    Finset.single_le_sum (f := fun i => (e.1 i - e'.1 i).natAbs) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
  have hL' : M + 1 ≤ (Lc : ℕ) := hL
  rw [Int.abs_eq_natAbs]
  have : (e.1 j - e'.1 j).natAbs < (Lc : ℕ) := by omega
  exact_mod_cast this

theorem diam_eventually (D : ℕ) : ∀ᶠ Lc : ℕ+ in atTop, (D : ℝ) ≤ (Lc : ℝ) / 2 := by
  filter_upwards [eventually_ge_atTop (⟨2 * D + 1, by omega⟩ : ℕ+)] with Lc hL
  have hL' : 2 * D + 1 ≤ (Lc : ℕ) := hL
  have h : ((2 * D + 1 : ℕ) : ℝ) ≤ ((Lc : ℕ) : ℝ) := by exact_mod_cast hL'
  push_cast at h
  have : ((Lc : ℕ) : ℝ) = (Lc : ℝ) := rfl
  linarith

/-- The `ℤ⁴` and torus slices of the coarse coordinates agree for `L_c` large. -/
theorem cf_eventually (f : Link ℤ) (α : LieIdx N) {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    ∀ᶠ Lc : ℕ+ in atTop,
      dirDeriv (cfT (projLink Lc f) α) 0 (fun j => projLink Lc (es j)) Xs = dirDeriv (cf f α) 0 es Xs := by
  filter_upwards [eventually_all.2 fun j => proj_eq_eventually f (es j)] with Lc h
  unfold dirDeriv
  have hfun : (fun t : Fin k → ℝ => cfT (projLink Lc f) α (0 + ∑ i, t i • atLink (projLink Lc (es i)) (Xs i))) =
      fun t => cf f α (0 + ∑ i, t i • atLink (es i) (Xs i)) := by
    funext t
    simp only [cfT, cf, zero_add, Finset.sum_apply, Pi.smul_apply, atLink, Pi.single_apply, h]
  rw [hfun]

/-- `dirDeriv` sees only fields with small entries. -/
theorem dirDeriv_congr_small {R : Type} [DecidableEq R] {k : ℕ} {F F' : Field R (Lie N) → ℝ} {η : ℝ}
    (hη : 0 < η) (h : ∀ B : Field R (Lie N), (∀ f, ‖B f‖ < η) → F B = F' B)
    (es : Fin k → Link R) (Xs : Fin k → Lie N) : dirDeriv F 0 es Xs = dirDeriv F' 0 es Xs := by
  set M := ∑ i, ‖Xs i‖
  have hM : ∀ (t : Fin k → ℝ) f, ‖(0 + ∑ i, t i • atLink (es i) (Xs i)) f‖ ≤ ‖t‖ * M := by
    intro t f
    rw [zero_add, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.smul_apply, norm_smul]
    refine mul_le_mul (norm_le_pi_norm t i) ?_ (norm_nonneg _) (norm_nonneg _)
    simp only [atLink, Pi.single_apply]
    split_ifs with h1
    · subst h1; rfl
    · simp
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hev : ∀ᶠ t : Fin k → ℝ in 𝓝 0, ‖t‖ < η / (M + 1) := by
    have := (continuous_norm (E := Fin k → ℝ)).tendsto 0
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  have h2 : (fun t : Fin k → ℝ => F (0 + ∑ i, t i • atLink (es i) (Xs i))) =ᶠ[𝓝 0]
      fun t => F' (0 + ∑ i, t i • atLink (es i) (Xs i)) := by
    filter_upwards [hev] with t ht
    refine h _ fun f => (hM t f).trans_lt ?_
    have h3 : ‖t‖ * M ≤ ‖t‖ * (M + 1) := by nlinarith [norm_nonneg t]
    have h4 : ‖t‖ * (M + 1) < η := by rwa [lt_div_iff₀ (by positivity)] at ht
    linarith
  unfold dirDeriv
  rw [(h2.iteratedFDeriv ℝ k).eq_of_nhds]

/-! ## The coordinates -/

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj}

/-- The coordinates of `Tz`: log `U_*` on the boxes, `B` at the coarse links, entries of `𝒞`. -/
abbrev ιT (K : Construction N ε) (y y' : Pt ℤ) (a a' : CellIdx 1 N) : Type :=
  ((STz K y y' a a' × LieIdx N) ⊕ (STz' y y' a a' × LieIdx N)) ⊕ (Pc K y × Pc K y')

/-- From coordinates to the arguments of `TzL`. -/
def asmT (K : Construction N ε) (y y' : Pt ℤ) (a a' : CellIdx 1 N) (w : ιT K y y' a a' → ℝ) :
    ((STz K y y' a a' → Lie N) × (STz' y y' a a' → Lie N)) × (Pc K y × Pc K y' → ℝ) :=
  ((fun e => ∑ α, w (Sum.inl (Sum.inl (e, α))) • lieBasis N α,
    fun f => ∑ α, w (Sum.inl (Sum.inr (f, α))) • lieBasis N α), fun qq => w (Sum.inr qq))

theorem asmT_contDiff (K : Construction N ε) (y y' : Pt ℤ) (a a' : CellIdx 1 N) :
    ContDiff ℝ ⊤ (asmT K y y' a a') := by
  refine ContDiff.prodMk (ContDiff.prodMk ?_ ?_) ?_
  · exact contDiff_pi.2 fun e => ContDiff.sum fun α _ => (contDiff_apply ℝ ℝ _).smul contDiff_const
  · exact contDiff_pi.2 fun f => ContDiff.sum fun α _ => (contDiff_apply ℝ ℝ _).smul contDiff_const
  · exact contDiff_pi.2 fun p => contDiff_apply ℝ ℝ _

/-- `Tz` in the coordinates. -/
def ΨT (K : Construction N ε) (y y' : Pt ℤ) (a a' : CellIdx 1 N) (w : ιT K y y' a a' → ℝ) : ℝ :=
  TzL K y y' a a' (asmT K y y' a a' w)

/-- The coordinates on `ℤ⁴`. -/
def Fz (K : Construction N ε) (Ustar : Field ℤ (SU N) → Field ℤ (SU N))
    (Cst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) (FI : FreeIx K.b N) (y y' : Pt ℤ)
    (a a' : CellIdx 1 N) : ιT K y y' a a' → Field ℤ (Lie N) → ℝ :=
  Sum.elim (Sum.elim (fun p => Gα Ustar p.1.1 p.2) (fun p => cf p.1.1 p.2))
    (fun qq => coarseChart (fun V => Cst V (πT FI y y' qq).1 (πT FI y y' qq).2) 1)

/-- The coordinates on the torus of side `L_c`. -/
def FTc (K : Construction N ε) (W : Fin (q + 1) → LocalAction N c Cj) {Lc : ℕ+}
    (U : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) (FI : FreeIx K.b N) (y y' : Pt ℤ)
    (a a' : CellIdx 1 N) : ιT K y y' a a' → Field (Torus Lc) (Lie N) → ℝ :=
  Sum.elim (Sum.elim
    (fun p => coarseChart (fun V => inner ℝ (lieBasis N p.2) (logSU (U V (projLink (K.fineSide Lc) p.1.1)))) 1)
    (fun p => cfT (projLink Lc p.1.1) p.2))
    (fun qq => coarseChart (fun V => CfieldT K (W 0) V (U V) (projF (hbF K Lc) (πT FI y y' qq).1)
      (projF (hbF K Lc) (πT FI y y' qq).2)) 1)

/-- **`T` in the coordinates**, for small `B`. -/
theorem repZ {r r' : ℝ} (hexp : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)}
    (hsm : ∀ V : Field ℤ (SU N), (∀ f, absSU (V f) ≤ r') → ∀ e, absSU (Ustar V e) ≤ r / 2)
    (Cst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) (FI : FreeIx K.b N) (y y' : Pt ℤ)
    (a a' : CellIdx 1 N) (B : Field ℤ (Lie N)) (hB : ∀ f, absSU (expSU (B f)) ≤ r') :
    coarseChart (fun V => Tz K y y' a a' (Ustar V) V (fun qq => Cst V (πT FI y y' qq).1 (πT FI y y' qq).2)) 1 B =
      ΨT K y y' a a' (fun i => Fz K Ustar Cst FI y y' a a' i B) := by
  have hV : ∀ f, absSU (expMul B 1 f) ≤ r' := fun f => by rw [expMul_one_apply]; exact hB f
  simp only [coarseChart, ΨT, TzL, asmT]
  refine Tz_local K y y' a a' _ _ _ _ _ (fun e he => ?_) (fun f hf => ?_)
  · rw [expMul_one_apply]
    simp only [extendZero, dif_pos he, Fz, Sum.elim_inl, Gα, coarseChart]
    rw [(lieBasis N).sum_repr', hexp _ (hsm _ hV e)]
  · rw [expMul_one_apply, expMul_one_apply]
    simp only [extendZero, dif_pos hf, Fz, Sum.elim_inl, Sum.elim_inr, cf]
    rw [(lieBasis N).sum_repr']

/-- **`T^L` in the coordinates**, for small `B`. -/
theorem repT {r r' cH : ℝ} (hexp : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V) {Lc : ℕ+}
    {U : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} (hU : CritT K (W 0) Lc r r' cH U)
    (FI : FreeIx K.b N) (y y' : Pt ℤ) (a a' : CellIdx 1 N) (B : Field (Torus Lc) (Lie N))
    (hB : ∀ f, absSU (expSU (B f)) ≤ r') :
    coarseChart (TL K W U FI y y' a a') 1 B = ΨT K y y' a a' (fun i => FTc K W U FI y y' a a' i B) := by
  have hV : ∀ f, absSU (expMul B 1 f) ≤ r' := fun f => by simpa [expMul] using hB f
  simp only [coarseChart, ΨT, TzL, asmT, TL]
  refine Tz_local K y y' a a' _ _ _ _ _ (fun e he => ?_) (fun f hf => ?_)
  · rw [expMul_one_apply]
    simp only [extendZero, dif_pos he, FTc, Sum.elim_inl, coarseChart, periodic]
    rw [(lieBasis N).sum_repr', hexp _ (hU.half _ hV _)]
  · rw [expMul_one_apply]
    simp only [extendZero, dif_pos hf, FTc, Sum.elim_inl, Sum.elim_inr, cfT, periodic]
    rw [(lieBasis N).sum_repr']
    simp [expMul]

/-! ## The limit -/

theorem abs_one_lt_T (hN : 0 < N) {Lc : ℕ+} {r' : ℝ} (hr' : 0 < r') :
    ∀ f : Link (Torus Lc), absSU ((1 : Field (Torus Lc) (SU N)) f) < r' := fun _ => by
  have h := absSU_expSU_le hN (0 : Lie N)
  rw [expSU_zero', norm_zero] at h
  rw [Pi.one_apply]
  linarith

/-- **The slice derivatives of `T^L` converge to those of `T`.** -/
theorem tz_lim (hN : 0 < N) {r r' cH : ℝ} (hr' : 0 < r') (hexp : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V)
    (hB : CritCoeff.Body K (W 0) r r') {Ustar : Field ℤ (SU N) → Field ℤ (SU N)}
    {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : IsCritFamZ K (W 0) r r' Ustar Cst Lst) (hU1 : Ustar 1 = 1)
    (hsm : ∀ V : Field ℤ (SU N), (∀ f, absSU (V f) ≤ r') → ∀ e, absSU (Ustar V e) ≤ r / 2)
    (UT : (Lc : ℕ+) → Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (hUT : ∀ Lc, CritT K (W 0) Lc r r' cH (UT Lc)) (FI : FreeIx K.b N) (y y' : Pt ℤ) (a a' : CellIdx 1 N)
    {n : ℕ} (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N) :
    Tendsto (fun Lc => dirDeriv (coarseChart (TL K W (UT Lc) FI y y' a a') 1) 0 (fun j => projLink Lc (fs j)) Ys)
      atTop (𝓝 (dirDeriv (coarseChart (fun V => Tz K y y' a a' (Ustar V) V
        (fun qq => Cst V (πT FI y y' qq).1 (πT FI y y' qq).2)) 1) 0 fs Ys)) := by
  obtain ⟨η, hη, hηA⟩ := exists_absSU_expSU_lt hN hr'
  have hrZ := dirDeriv_congr_small hη (fun B hB' => repZ hexp hsm Cst FI y y' a a' B fun f => (hηA _ (hB' f)).le)
    fs Ys
  have hrT : ∀ Lc, dirDeriv (coarseChart (TL K W (UT Lc) FI y y' a a') 1) 0 (fun j => projLink Lc (fs j)) Ys =
      dirDeriv (fun B => ΨT K y y' a a' fun i => FTc K W (UT Lc) FI y y' a a' i B) 0
        (fun j => projLink Lc (fs j)) Ys := fun Lc =>
    dirDeriv_congr_small hη (fun B hB' => repT hexp (hUT Lc) FI y y' a a' B fun f => (hηA _ (hB' f)).le) _ Ys
  simp only [hrZ, hrT]
  have hIT : ∀ Lc, IsCritFamT K (W 0) r r' (UT Lc) := fun Lc V hV => (hUT Lc).crit V hV
  -- smoothness
  have hsZ : ∀ m : ℕ, ∀ i, SmoothSlicesAt m (Fz K Ustar Cst FI y y' a a' i) 0 := by
    intro m i
    obtain ⟨c₁, C₁, -, hBZ, -⟩ := hB.2.1 m
    have h := hBZ Ustar Cst Lst hfam 1 (abs_one_lt K hr')
    rcases i with (⟨e, α⟩ | ⟨f, α⟩) | qq
    · exact (h.1 e α).1
    · obtain ⟨c, C, -, hc⟩ := decay_cf (f : Link ℤ) α m
      exact hc.1
    · exact ((h.2 (πT FI y y' qq).1 (πT FI y y' qq).2).2.1).1
  have hsT : ∀ m : ℕ, ∀ Lc, ∀ i, SmoothSlicesAt m (FTc K W (UT Lc) FI y y' a a' i) 0 := by
    intro m Lc i
    obtain ⟨c₁, C₁, -, -, hBT⟩ := hB.2.1 m
    have h := hBT Lc (K.fineSide Lc) rfl (UT Lc) (hIT Lc) 1 (abs_one_lt_T hN hr')
    rcases i with (⟨e, α⟩ | ⟨f, α⟩) | qq
    · exact (h.1 _ α).1
    · exact cfT_smooth _ α m
    · exact ((h.2 _ _).2.1).1
  -- convergence of the slice derivatives
  have hd : ∀ i, ∀ k ≤ n, ∀ v : Fin k → Fin n,
      Tendsto (fun Lc => dirDeriv (FTc K W (UT Lc) FI y y' a a' i) 0 (fun j => projLink Lc (fs (v j)))
        (fun j => Ys (v j))) atTop
        (𝓝 (dirDeriv (Fz K Ustar Cst FI y y' a a' i) 0 (fun j => fs (v j)) (fun j => Ys (v j)))) := by
    intro i k _ v
    obtain ⟨C₂, hC₂, hcmp⟩ := hB.2.2.1 k
    have hc := fun Lc => hcmp Ustar Cst Lst hfam Lc (K.fineSide Lc) rfl (UT Lc) (hIT Lc)
    rcases i with (⟨e, α⟩ | ⟨f, α⟩) | qq
    · refine tendsto_of_unit _ _ _ _ hC₂ (hsZ k _) (Eventually.of_forall fun Lc => hsT k Lc _) ?_
      filter_upwards [diam_eventually (ptDiam (Fin.append ![cellZ K.b (e : Link ℤ).1]
        fun j => (fs (v j)).1))] with Lc hD Ys' hY'
      exact ((hc Lc) (fun j => fs (v j)) Ys' hY').1 e α hD
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [cf_eventually (f : Link ℤ) α (fun j => fs (v j)) (fun j => Ys (v j))] with Lc h
      exact h.symm
    · refine tendsto_of_unit _ _ _ _ hC₂ (hsZ k _) (Eventually.of_forall fun Lc => hsT k Lc _) ?_
      filter_upwards [diam_eventually (ptDiam (Fin.append ![cellZ K.b (πT FI y y' qq).1.1.1.1,
        cellZ K.b (πT FI y y' qq).2.1.1.1] fun j => (fs (v j)).1))] with Lc hD Ys' hY'
      exact (((hc Lc) (fun j => fs (v j)) Ys' hY').2 _ _ _ _ (projF_fst _ _) (projF_fst _ _) hD).2.1
  have h0 : ∀ i, Tendsto (fun Lc => FTc K W (UT Lc) FI y y' a a' i 0) atTop
      (𝓝 (Fz K Ustar Cst FI y y' a a' i 0)) := by
    intro i
    have h := hd i 0 (Nat.zero_le n) Fin.elim0
    simp only [dirDeriv_zero_ord] at h
    exact h
  -- the value at `0`
  have hval : (fun i => Fz K Ustar Cst FI y y' a a' i 0) =
      fun i => Sum.elim (Sum.elim (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)))
        (fun qq => Cst 1 (πT FI y y' qq).1 (πT FI y y' qq).2) i := by
    have h1 : expMul (0 : Field ℤ (Lie N)) 1 = 1 := by funext l; simp [expMul, expSU_zero']
    funext i
    rcases i with (⟨e, α⟩ | ⟨f, α⟩) | qq
    · simp [Fz, Gα, coarseChart, h1, hU1, logSU_one]
    · simp [Fz, cf]
    · simp [Fz, coarseChart, h1]
  have hasm : asmT K y y' a a' (fun i => Fz K Ustar Cst FI y y' a a' i 0) =
      (0, fun qq => Cst 1 (πT FI y y' qq).1 (πT FI y y' qq).2) := by
    rw [hval]
    simp only [asmT, Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero]
    rfl
  have hΨ : ContDiffAt ℝ n (ΨT K y y' a a') (fun i => Fz K Ustar Cst FI y y' a a' i 0) := by
    show ContDiffAt ℝ n (fun w => TzL K y y' a a' (asmT K y y' a a' w)) _
    exact cdComp (contDiffAt_Tz K y y' a a' _ n) ((asmT_contDiff K y y' a a').of_le le_top).contDiffAt hasm
  exact slice_tendsto (ΨT K y y' a a') (Fz K Ustar Cst FI y y' a a') (fun Lc => FTc K W (UT Lc) FI y y' a a')
    fs Ys hΨ (hsZ n) (Eventually.of_forall fun Lc => hsT n Lc) h0 hd

end YMFlow.M2.Proofs.FixedField.S4
