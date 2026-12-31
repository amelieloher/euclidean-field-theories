module

public import YMFlow.M2.Proofs.FixedField.S4.JetLim
public import YMFlow.M2.Proofs.FixedField.S4.TzLim
import YMFlow.Lib.Misc.Misc14

/-!
# l.fixedfield, helper: the derivatives of `T ∘ exp` at `0` are `Λ(J_∞)`

On one torus, the derivative of the Schur complement of the family at the radii `r₀, r'₀` is `Λ` of its jets
(`tor_der_UT`: `tor_der` for a family at a small radius, equal near `V = 1`). The `Λ` of the torus jets at the
projected links converge to `Λ(J_∞)` on `ℤ⁴`, `J_∞ k = D^kW₀(1)` (`lam_lim`: for `L_c` large `projLink` is injective
on the finitely many links, so the sums are reindexed, and `jet_lim` termwise). With `tz_lim` and uniqueness of
limits: `dirDeriv(T ∘ exp)(0)[fs, Ys] = Λ(J_∞)(L0Z, tdirsZ)` (`t_lim`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow S1 S2 S3

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}
variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj}

theorem SwapOK.mono {f : Link ℤ} {u : Lie N} {ρ ρ' : ℝ} (h : SwapOK K f u ρ) (hρ : ρ' ≤ ρ) :
    SwapOK K f u ρ' := by
  intro U V hU hV
  refine h U V (fun l hl => ?_) ?_
  · obtain ⟨A, hA, hA'⟩ := hU l hl
    exact ⟨A, hA.trans_le hρ, hA'⟩
  · obtain ⟨A, hA, hA'⟩ := hV
    exact ⟨A, hA.trans_le hρ, hA'⟩

/-- **The torus derivative for the family at the radii `r₀, r'₀`.** -/
theorem tor_der_UT (hN : 0 < N) (H : HaarChart N) {r₀ r'₀ cH₀ : ℝ} (hB₀ : CritField.Body K (W 0) r₀ r'₀)
    (hr₀ : 0 < r₀) (hr'₀ : 0 < r'₀)
    (hcrit : ∀ r, 0 < r → r ≤ r₀ → ∃ s, 0 < s ∧ ∀ r', 0 < r' → r' ≤ s → CritField.Body K (W 0) r r')
    {Lc : ℕ+} {UT : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
    (hT₀ : CritT K (W 0) Lc r₀ r'₀ cH₀ UT) {y y' : Pt ℤ} {a a' : CellIdx 1 N} (FI : FreeIx K.b N)
    (hL : 2 * DK K < ((K.fineSide Lc : ℕ+) : ℤ)) (hyy : ∀ j, |y j - y' j| < ((Lc : ℕ+) : ℤ))
    {n : ℕ} (hn : n + 2 ≤ 6) (fsT : Fin n → Link (Torus Lc)) (Ys : Fin n → Lie N) :
    dirDeriv (coarseChart (TL K W UT FI y y' a a') 1) 0 fsT Ys =
      Lam (jetF (FL K W UT)) (L0 (projLink Lc (y, a.2.1)) (projLink Lc (y', a'.2.1)) fsT)
        (tdirs (projLink Lc (y, a.2.1)) (projLink Lc (y', a'.2.1)) (lieBasis N a.2.2) (lieBasis N a'.2.2) fsT Ys) := by
  obtain ⟨ρ₁, hρ₁, hS1⟩ := swap_near K (y, a.2.1) (lieBasis N a.2.2)
  obtain ⟨ρ₂, hρ₂, hS2⟩ := swap_near K (y', a'.2.1) (lieBasis N a'.2.2)
  obtain ⟨δ, C, r, r', cH, Us, hR, hU, hr, hr', hcH, hrδ2, hrρ, -, η, hη, heq⟩ :=
    small_family H hB₀ hr₀ hr'₀ hcrit hT₀ (lt_min hρ₁ hρ₂) one_pos
  have h := tor_der hN hR hU hr hr' hcH hrδ2 hrρ FI (hS1.mono (min_le_left _ _))
    (hS2.mono (min_le_right _ _)) hL hyy hn fsT Ys
  have hTL : coarseChart (TL K W Us FI y y' a a') 1 =ᶠ[𝓝 0] coarseChart (TL K W UT FI y y' a a') 1 :=
    coarse_germ hN hη fun V hV => by simp only [TL, heq V hV]
  have hFL : coarseChart (FL K W Us) 1 =ᶠ[𝓝 0] coarseChart (FL K W UT) 1 :=
    coarse_germ hN hη fun V hV => by simp only [FL, heq V hV]
  have hJ : jetF (FL K W Us) = jetF (FL K W UT) := by
    funext k ls Zs
    exact dirDeriv_congr hFL ls Zs
  rw [← dirDeriv_congr hTL, h, hJ]

section Z

variable {n : ℕ}

/-- The directions on `ℤ⁴`: `(0, Y_i at fs_i)` for `i < n`, then `(u at g, 0)`, `(u' at g', 0)`. -/
def tdirsZ (g g' : Link ℤ) (u u' : Lie N) (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N) :
    Fin (n + 2) → Field ℤ (Lie N) × Field ℤ (Lie N) :=
  Fin.snoc (α := fun _ => Field ℤ (Lie N) × Field ℤ (Lie N))
    (Fin.snoc (α := fun _ => Field ℤ (Lie N) × Field ℤ (Lie N))
      (fun i => ((0 : Field ℤ (Lie N)), atLink (fs i) (Ys i))) (atLink g u, 0)) (atLink g' u', 0)

/-- The links of the directions on `ℤ⁴`. -/
def L0Z (g g' : Link ℤ) (fs : Fin n → Link ℤ) : Finset (Link ℤ) :=
  insert g (insert g' (Finset.univ.image fs))

theorem atLink_proj {Lc : ℕ+} {f l : Link ℤ} (h : projLink Lc l = projLink Lc f ↔ l = f) (Y : Lie N) :
    atLink (projLink Lc f) Y (projLink Lc l) = atLink f Y l := by
  simp only [atLink, Pi.single_apply, h]

theorem tdirs_proj {Lc : ℕ+} {g g' : Link ℤ} {u u' : Lie N} {fs : Fin n → Link ℤ} {Ys : Fin n → Lie N}
    {l : Link ℤ} (hinj : ∀ f ∈ L0Z g g' fs, (projLink Lc l = projLink Lc f ↔ l = f)) (k : Fin (n + 2)) :
    (tdirs (projLink Lc g) (projLink Lc g') u u' (fun i => projLink Lc (fs i)) Ys k).1 (projLink Lc l) =
        (tdirsZ g g' u u' fs Ys k).1 l ∧
      (tdirs (projLink Lc g) (projLink Lc g') u u' (fun i => projLink Lc (fs i)) Ys k).2 (projLink Lc l) =
        (tdirsZ g g' u u' fs Ys k).2 l := by
  have hg := hinj g (by simp [L0Z])
  have hg' := hinj g' (by simp [L0Z])
  have hf : ∀ i, (projLink Lc l = projLink Lc (fs i) ↔ l = fs i) := fun i =>
    hinj (fs i) (by simp [L0Z])
  refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun i => ?_) k) k
  · simp only [tdirs, tdirsZ, Fin.snoc_last]
    exact ⟨atLink_proj hg' u', rfl⟩
  · simp only [tdirs, tdirsZ, Fin.snoc_last, Fin.snoc_castSucc]
    exact ⟨atLink_proj hg u, rfl⟩
  · simp only [tdirs, tdirsZ, Fin.snoc_castSucc]
    exact ⟨rfl, atLink_proj (hf i) (Ys i)⟩

theorem L0_proj (Lc : ℕ+) (g g' : Link ℤ) (fs : Fin n → Link ℤ) :
    L0 (projLink Lc g) (projLink Lc g') (fun i => projLink Lc (fs i)) = (L0Z g g' fs).image (projLink Lc) := by
  simp only [L0, L0Z, Finset.image_insert, Finset.image_image]
  rfl

/-- `Λ` on the torus at the projected links, reindexed by the links of `ℤ⁴`. -/
theorem lam_proj {Lc : ℕ+} (J : (k : ℕ) → (Fin k → Link (Torus Lc)) → (Fin k → Lie N) → ℝ)
    (g g' : Link ℤ) (u u' : Lie N) (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N)
    (hinj : ∀ l ∈ L0Z g g' fs, ∀ f ∈ L0Z g g' fs, (projLink Lc l = projLink Lc f ↔ l = f)) :
    Lam J (L0 (projLink Lc g) (projLink Lc g') (fun i => projLink Lc (fs i)))
        (tdirs (projLink Lc g) (projLink Lc g') u u' (fun i => projLink Lc (fs i)) Ys) =
      ∑ c : OrderedFinpartition (n + 2), ∑ ls : Fin c.length → L0Z g g' fs,
        J c.length (fun j => projLink Lc (ls j : Link ℤ)) (fun j => wv (tdirsZ g g' u u' fs Ys) c j (ls j)) := by
  set S := L0Z g g' fs
  set T := L0 (projLink Lc g) (projLink Lc g') (fun i => projLink Lc (fs i))
  have hT : T = S.image (projLink Lc) := L0_proj Lc g g' fs
  let e : S → T := fun l => ⟨projLink Lc l, hT ▸ Finset.mem_image_of_mem _ l.2⟩
  have he : Function.Bijective e := by
    refine ⟨fun l l' h => Subtype.ext ((hinj l l.2 l' l'.2).1 (congrArg Subtype.val h)), fun t => ?_⟩
    have ht : (t : Link (Torus Lc)) ∈ S.image (projLink Lc) := hT ▸ t.2
    rw [Finset.mem_image] at ht
    obtain ⟨l, hl, hlt⟩ := ht
    exact ⟨⟨l, hl⟩, Subtype.ext hlt⟩
  unfold Lam
  refine Finset.sum_congr rfl fun c _ => ?_
  refine (Fintype.sum_bijective (fun ls => e ∘ ls) he.comp_left _ _ fun ls => ?_).symm
  simp only [Function.comp_apply, e]
  congr 1
  funext j
  unfold wv
  have h := fun k => tdirs_proj (u := u) (u' := u') (Ys := Ys) (hinj (ls j) (ls j).2) k
  simp only [fun k => (h k).1, fun k => (h k).2]

end Z

theorem hL_eventually (K : Construction N ε) :
    ∀ᶠ Lc : ℕ+ in atTop, 2 * DK K < ((K.fineSide Lc : ℕ+) : ℤ) := by
  filter_upwards [eventually_ge_atTop (⟨(2 * DK K).toNat + 1, by omega⟩ : ℕ+)] with Lc hLc
  have h1 : (2 * DK K).toNat + 1 ≤ (Lc : ℕ) := hLc
  have h4 := Int.self_le_toNat (2 * DK K)
  have h3 : (Lc : ℕ) ≤ K.b * Lc := Nat.le_mul_of_pos_left _ (Lib.Misc.K_b_pos K)
  have h2 : ((K.fineSide Lc : ℕ+) : ℕ) = K.b * Lc := rfl
  have h5 : 2 * DK K < ((Lc : ℕ) : ℤ) := by
    generalize (2 * DK K).toNat = t at h1 h4
    omega
  have h6 : ((Lc : ℕ) : ℤ) ≤ (((K.fineSide Lc : ℕ+) : ℕ) : ℤ) := by
    rw [h2]
    exact_mod_cast h3
  exact lt_of_lt_of_le h5 h6

theorem hyy_eventually (y y' : Pt ℤ) : ∀ᶠ Lc : ℕ+ in atTop, ∀ j, |y j - y' j| < ((Lc : ℕ+) : ℤ) := by
  rw [eventually_all]
  intro j
  filter_upwards [eventually_ge_atTop (⟨(y j - y' j).natAbs + 1, by omega⟩ : ℕ+)] with Lc hLc
  have h1 : (y j - y' j).natAbs + 1 ≤ (Lc : ℕ) := hLc
  have h2 : ((y j - y' j).natAbs : ℤ) + 1 ≤ ((Lc : ℕ) : ℤ) := by exact_mod_cast h1
  rw [Int.abs_eq_natAbs]
  exact lt_of_lt_of_le (lt_add_one _) h2

/-- **The limit of the torus `Λ`.** -/
theorem lam_lim (hN : 0 < N) (H : HaarChart N) {P : ℕ → (l : ℕ) → Form N l} (hP : IsBlockAverage K W P)
    {r₀ r'₀ cH₀ : ℝ} (hB₀ : CritField.Body K (W 0) r₀ r'₀) (hr₀ : 0 < r₀) (hr'₀ : 0 < r'₀)
    (hcrit : ∀ r, 0 < r → r ≤ r₀ → ∃ s, 0 < s ∧ ∀ r', 0 < r' → r' ≤ s → CritField.Body K (W 0) r r')
    (UT : (Lc : ℕ+) → Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (hT₀ : ∀ Lc, CritT K (W 0) Lc r₀ r'₀ cH₀ (UT Lc))
    (h02 : ∀ es Xs, P 0 2 es Xs = actionForms W 0 2 es Xs) (h13 : ∀ es Xs, P 1 3 es Xs = actionForms W 0 3 es Xs)
    (h24 : ∀ es Xs, P 2 4 es Xs = actionForms W 0 4 es Xs) (hD1 : ∀ es Xs, actionForms W 0 1 es Xs = 0)
    (g g' : Link ℤ) (u u' : Lie N) {n : ℕ} (hn : n ≤ 2) (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N) :
    Tendsto (fun Lc => Lam (jetF (FL K W (UT Lc))) (L0 (projLink Lc g) (projLink Lc g') (fun i => projLink Lc (fs i)))
        (tdirs (projLink Lc g) (projLink Lc g') u u' (fun i => projLink Lc (fs i)) Ys)) atTop
      (𝓝 (Lam (fun k ls Zs => actionForms W 0 k ls Zs) (L0Z g g' fs) (tdirsZ g g' u u' fs Ys))) := by
  have hev : ∀ᶠ Lc : ℕ+ in atTop, ∀ l ∈ L0Z g g' fs, ∀ f ∈ L0Z g g' fs, (projLink Lc l = projLink Lc f ↔ l = f) := by
    rw [eventually_all_finset]
    intro l _
    rw [eventually_all_finset]
    intro f _
    exact proj_eq_eventually l f
  have hsum : (fun Lc : ℕ+ => ∑ c : OrderedFinpartition (n + 2), ∑ ls : Fin c.length → L0Z g g' fs,
      jetF (FL K W (UT Lc)) c.length (fun j => projLink Lc (ls j : Link ℤ))
        (fun j => wv (tdirsZ g g' u u' fs Ys) c j (ls j))) =ᶠ[atTop]
      fun Lc => Lam (jetF (FL K W (UT Lc))) (L0 (projLink Lc g) (projLink Lc g') (fun i => projLink Lc (fs i)))
        (tdirs (projLink Lc g) (projLink Lc g') u u' (fun i => projLink Lc (fs i)) Ys) :=
    hev.mono fun Lc h => (lam_proj _ g g' u u' fs Ys h).symm
  refine Tendsto.congr' hsum ?_
  unfold Lam
  refine tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun ls _ => ?_
  have h1 : 1 ≤ c.length := c.length_pos (by omega)
  have h4 : c.length ≤ 4 := c.length_le.trans (by omega)
  exact jet_lim hN H hP hB₀ hr₀ hr'₀ hcrit UT hT₀ h02 h13 h24 hD1 h1 h4 _ _

/-- **`dirDeriv(T ∘ exp)(0)[fs, Ys] = Λ(J_∞)`**, `n ≤ 2`. -/
theorem t_lim (hN : 0 < N) (H : HaarChart N) {P : ℕ → (l : ℕ) → Form N l} (hP : IsBlockAverage K W P)
    {r r' cH : ℝ} (hBF : CritField.Body K (W 0) r r') (hr : 0 < r) (hr' : 0 < r')
    (hcrit : ∀ r₁, 0 < r₁ → r₁ ≤ r → ∃ s, 0 < s ∧ ∀ r'₁, 0 < r'₁ → r'₁ ≤ s → CritField.Body K (W 0) r₁ r'₁)
    (hexp : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V)
    (hB : CritCoeff.Body K (W 0) r r') {Ustar : Field ℤ (SU N) → Field ℤ (SU N)}
    {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : IsCritFamZ K (W 0) r r' Ustar Cst Lst) (hU1 : Ustar 1 = 1)
    (hsm : ∀ V : Field ℤ (SU N), (∀ f, absSU (V f) ≤ r') → ∀ e, absSU (Ustar V e) ≤ r / 2)
    (UT : (Lc : ℕ+) → Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (hUT : ∀ Lc, CritT K (W 0) Lc r r' cH (UT Lc))
    (h02 : ∀ es Xs, P 0 2 es Xs = actionForms W 0 2 es Xs) (h13 : ∀ es Xs, P 1 3 es Xs = actionForms W 0 3 es Xs)
    (h24 : ∀ es Xs, P 2 4 es Xs = actionForms W 0 4 es Xs) (hD1 : ∀ es Xs, actionForms W 0 1 es Xs = 0)
    (FI : FreeIx K.b N) (y y' : Pt ℤ) (a a' : CellIdx 1 N) {n : ℕ} (hn : n ≤ 2) (fs : Fin n → Link ℤ)
    (Ys : Fin n → Lie N) :
    dirDeriv (coarseChart (fun V => Tz K y y' a a' (Ustar V) V
        (fun qq => Cst V (πT FI y y' qq).1 (πT FI y y' qq).2)) 1) 0 fs Ys =
      Lam (fun k ls Zs => actionForms W 0 k ls Zs) (L0Z (y, a.2.1) (y', a'.2.1) fs)
        (tdirsZ (y, a.2.1) (y', a'.2.1) (lieBasis N a.2.2) (lieBasis N a'.2.2) fs Ys) := by
  have h1 := tz_lim hN hr' hexp hB hfam hU1 hsm UT hUT FI y y' a a' fs Ys
  have h2 := lam_lim hN H hP hBF hr hr' hcrit UT hUT h02 h13 h24 hD1 (y, a.2.1) (y', a'.2.1)
    (lieBasis N a.2.2) (lieBasis N a'.2.2) hn fs Ys
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [hL_eventually K, hyy_eventually y y'] with Lc hL hyy
  exact (tor_der_UT hN H hBF hr hr' hcrit (hUT Lc) FI hL hyy (by omega) _ Ys).symm

end YMFlow.M2.Proofs.FixedField.S4
