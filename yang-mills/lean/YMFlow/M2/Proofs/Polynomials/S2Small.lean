module

public import YMFlow.M2.Proofs.Polynomials.HalfData

/-!
# Polynomials, helper: crude bounds for the small `β` (`C₀ ≤ β < A₀(n, p, ε)`)

* `|P(V)| ≤ (Σ|P|) max(1, ρ)^D` at a field `V` with `|V| ≤ ρ`;
* the formal averages: `⟨f⟩_j(B) = Z_j(B)` with kernels `Z_j` (x.polybridge `Bridge`) of locality norm at most
  `C_j ‖f‖_loc` (x.polybridge `Loc`), so `|⟨f⟩_j(B)| ≤ C_j max(1, ρ)^{d+n}` for `|B| ≤ ρ`, `j ≤ n`, uniformly in the
  data.
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ}

/-- **The value of a polynomial by its coefficients.** -/
theorem abs_polyEvalT_le' {X : Type} [Fintype X] (P : (d : ℕ) → (Fin d → X × LieIdx N) → ℝ) (D : ℕ)
    (V : X → Lie N) {ρ : ℝ} (hV : ∀ x, ‖V x‖ ≤ ρ) :
    |M2.polyEvalT P D V| ≤ (∑ a ∈ Finset.range (D + 1), ∑ s, |P a s|) * max 1 ρ ^ D := by
  have hm : 1 ≤ max 1 ρ := le_max_left _ _
  unfold M2.polyEvalT M2.kernEvalT
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hi : ∀ i, |inner ℝ (lieBasis N (s i).2) (V (s i).1)| ≤ max 1 ρ := fun i => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [(lieBasis N).orthonormal.1 (s i).2, one_mul]
    exact (hV _).trans (le_max_right _ _)
  calc ∏ i, |inner ℝ (lieBasis N (s i).2) (V (s i).1)| ≤ ∏ _i : Fin a, max 1 ρ :=
        Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => hi i
    _ = max 1 ρ ^ a := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ max 1 ρ ^ D := pow_le_pow_right₀ hm (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))

theorem abs_polyFn_le {Lc Lf : ℕ+} (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (d : ℕ)
    {A : Field (Torus Lf) (Lie N)} {B : Field (Torus Lc) (Lie N)} {ρ : ℝ} (hA : ∀ e, ‖A e‖ ≤ ρ)
    (hB : ∀ f, ‖B f‖ ≤ ρ) :
    |M2.PolyBridge.polyFn P d A B| ≤ (∑ a ∈ Finset.range (d + 1), ∑ s, |P a s|) * max 1 ρ ^ d :=
  abs_polyEvalT_le' P d _ fun x => by
    rcases x with e | f
    · exact hA e
    · exact hB f

variable {ε : ℝ} {K : Construction N ε} {c : ℝ}

/-- **The formal averages are bounded uniformly in the data** (on the fields `|B| ≤ ρ`, for `j ≤ n`). -/
theorem formalAvg_crude (hPB : M2.PolyBridge.Stmt N) (hV : M2.Vertices.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K)
    (hGE : M2.GaussEquation.Stmt N ε K) (hc : 0 < c) (Cj : ℕ → ℝ) (q : ℕ) (u CW : ℝ) (CR : ℝ → ℝ → ℝ)
    (H : HaarChart N) (d : ℕ) {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    ∃ Kf : ℝ, 0 ≤ Kf ∧ ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    M2.OneStepDataWith K q W u CW CR →
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (Yset : Finset (Pt (Torus (F.side m))))
      (P : MFam (Link (Torus (F.side m))) (Link (Torus (F.side (m + 1)))) N), P.DegLE d →
      polyLocNorm (posAllT K.b (F.side (m + 1)) (F.side m)) Yset ν P ≤ ENNReal.ofReal 1 →
      ∀ (B : Field (Torus (F.side (m + 1))) (Lie N)) {ρ : ℝ}, (∀ f, ‖B f‖ ≤ ρ) → ∀ j ≤ n,
        |formalAvgT (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
          (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
          (fun i => M2.PolyBridge.polyFn (vtx K H q (W F m hm1.prev) (F.side (m + 1)) (F.side m) i) (i + 2))
          (M2.PolyBridge.polyFn P d) j B| ≤ Kf * max 1 ρ ^ (d + n) := by
  obtain ⟨c₀, CΓ, hc₀, hCΓ, hdec⟩ := exists_decay classFact hFl hc Cj CW
  have hCΓ0 : 0 ≤ CΓ := by linarith
  set c₀' := min c₀ (c / 2)
  have hc₀' : 0 < c₀' := lt_min hc₀ (half_pos hc)
  have hY := fun i : ℕ => vtx_norm (q := q) (Cj := Cj) hV hc hc₀'.le (min_le_right _ _) i
  choose CY hCY0 hCY using hY
  set C₀n := max CΓ (∑ i ∈ Finset.range (n + 1), CY i)
  have hloc := fun j : ℕ => hPB.2.2.2.2.1 K.b ν c₀' C₀n d j hν hc₀'
  choose ν' CL hν' hL using hloc
  refine ⟨∑ j ∈ Finset.range (n + 1), max (CL j) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, ?_⟩
  intro W hW F m hm1 Yset P hP hPn B ρ hB j hj
  have hW0 := hW.2.2.1 F m hm1.prev
  have hS := covPSDT_data hGE hW F m hm1
  have hsym := gamma_symm_data hGE (W F m hm1.prev 0) hW0 F m hm1
  obtain ⟨hdΓ, hdJ⟩ := hdec (W F m hm1.prev 0) hW0 F m hm1
  have hexp : ∀ x : ℝ, 0 ≤ x → CΓ * Real.exp (-(c₀ * x)) ≤ C₀n * Real.exp (-(c₀' * x)) := fun x hx =>
    mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hx)))
      (Real.exp_pos _).le (hCΓ0.trans (le_max_left _ _))
  set Ys := vtx K H q (W F m hm1.prev) (F.side (m + 1)) (F.side m)
  rw [hPB.2.2.2.1 (F.side (m + 1)) (F.side m) _ _ Ys P d hS hsym (vtx_degLE hV H (W F m hm1.prev) _ _) hP j B]
  have hZ := hL j (F.side (m + 1)) (F.side m)
    (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
    (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) Ys P Yset (F.side_succ hm1)
    (fun e e' => (hdΓ e e').trans (hexp _ (Nat.cast_nonneg _)))
    (fun e f => (hdJ e f).trans (hexp _ (Nat.cast_nonneg _)))
    (fun i hi1 hij => ⟨vtx_degLE hV H (W F m hm1.prev) _ _ i, fun d' =>
      (hCY i H (W F m hm1.prev) _ _ (F.side_succ hm1) d').trans (ENNReal.ofReal_le_ofReal
        ((Finset.single_le_sum (fun k _ => hCY0 k) (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)))⟩)
    hP
  set Z := formalAvgZ (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
    (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) Ys j P
  have hsum : ∑ a ∈ Finset.range (d + j + 1), ∑ s, |Z a s| ≤ max (CL j) 0 := by
    have h1 := (ofReal_sum_abs_le_polyLocNorm (posAllT K.b (F.side (m + 1)) (F.side m) ∘ Sum.inr) Yset
      (hν' j).le Z (d + j)).trans hZ
    have h2 : ENNReal.ofReal (CL j) * polyLocNorm (posAllT K.b (F.side (m + 1)) (F.side m)) Yset ν P ≤
        ENNReal.ofReal (max (CL j) 0) := by
      calc ENNReal.ofReal (CL j) * polyLocNorm (posAllT K.b (F.side (m + 1)) (F.side m)) Yset ν P
          ≤ ENNReal.ofReal (max (CL j) 0) * ENNReal.ofReal 1 :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hPn
        _ = ENNReal.ofReal (max (CL j) 0) := by rw [ENNReal.ofReal_one, mul_one]
    exact (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).1 (h1.trans h2)
  have hm1' : 1 ≤ max 1 ρ := le_max_left _ _
  refine (abs_polyEvalT_le' Z (d + j) B hB).trans ?_
  calc (∑ a ∈ Finset.range (d + j + 1), ∑ s, |Z a s|) * max 1 ρ ^ (d + j)
      ≤ max (CL j) 0 * max 1 ρ ^ (d + n) :=
        mul_le_mul hsum (pow_le_pow_right₀ hm1' (by omega)) (by positivity) (le_max_right _ _)
    _ ≤ (∑ j ∈ Finset.range (n + 1), max (CL j) 0) * max 1 ρ ^ (d + n) :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun k _ => le_max_right (CL k) 0)
          (Finset.mem_range.2 (by omega))) (by positivity)

end YMFlow.M2.Proofs.Polynomials
