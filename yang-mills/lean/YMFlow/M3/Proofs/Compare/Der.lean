module

public import YMFlow.M3.Proofs.Compare.Func
public import YMFlow.Lib.Ward.Ward10
public import YMFlow.Lib.Misc.PI1
public import YMFlow.Lib.Misc.RL2

/-!
# l.compare: the graphs along a straight line of pairs

The lines `sG`, `sN` are linear in the kernels; the graphs of (e.functional) with one vertex are polynomials of degree
two, those with two vertices of degree three along `G + hD`, `N + hE` (`two_var`); a polynomial in `h` with
coefficients in the power series has the derivative its linear coefficient (`hasDerivAt_T3`). The weights of the cubic
and the ghost graph with the cutoff `χ_R` are bounded by one and vanish unless the line `0` is shorter than `2R` up to
the spreads of the vertices (`wC_ok`, `wL_ok`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ}

/-! ## Linearity of the lines -/

theorem sG_lin (G D : TKer N JLink JLink) (h : ℝ) : sG (G + h • D) = sG G + h • sG D := by
  funext n x y
  rcases x with x | x <;> rcases y with y | y <;> simp [sG, sblk]

theorem sN_lin (Nk E : TKer N (Pt ℤ) JLink) (h : ℝ) : sN (Nk + h • E) = sN Nk + h • sN E := by
  funext n x y
  rcases x with x | x <;> rcases y with y | y <;> simp [sN, sblk]

theorem adj_lin {S S' : Type} (F F' : TKer N S S') (h : ℝ) : (F + h • F').adj = F.adj + h • F'.adj := by
  funext n x y
  simp [TKer.adj, Matrix.transpose_add, Matrix.transpose_smul]

theorem KG.smul {κ S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {Λ : κ → ℝ} {F : κ → TKer N S S'}
    (h : KG dS dS' Λ F) (c : ℝ) : KG dS dS' Λ fun i => c • F i := by
  obtain ⟨C, hC, K, hF⟩ := h
  refine ⟨|c| * C, by positivity, K, fun i n s s' α β => ?_⟩
  show |c * F i n s s' α β| ≤ _
  rw [abs_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hF i n s s' α β).trans (le_of_eq (by ring))) (abs_nonneg c)

/-! ## Polynomials with coefficients in the power series -/

theorem hasDerivAt_T3 {f : ℝ → T3} {θ : ℝ} {A B C D : T3}
    (hf : ∀ ϑ, f ϑ = A + (ϑ - θ) • B + (ϑ - θ) ^ 2 • C + (ϑ - θ) ^ 3 • D) (n : Fin 3) :
    HasDerivAt (fun ϑ => f ϑ n) (B n) θ := by
  have e : (fun ϑ => f ϑ n) = fun ϑ => A n + (ϑ - θ) * B n + (ϑ - θ) ^ 2 * C n + (ϑ - θ) ^ 3 * D n := by
    funext ϑ
    rw [hf ϑ]
    simp only [T3.add_ap, T3.smul_ap]
  rw [e]
  have h1 : HasDerivAt (fun ϑ : ℝ => ϑ - θ) 1 θ := (hasDerivAt_id θ).sub_const θ
  have h2 := (((h1.mul_const (B n)).const_add (A n)).add ((h1.pow 2).mul_const (C n))).add ((h1.pow 3).mul_const (D n))
  refine h2.congr_deriv ?_
  simp

/-! ## The weights with the cutoff -/

/-- A slot is near the centre of its vertex. -/
theorem near_centre {b : ℕ} (p : Fin 3 → JSite) (a : Fin 3) :
    enorm4 ((jointSiteSites b).pos (p a) - (1 / 3 : ℝ) • ((jointSiteSites b).pos (p 0) + (jointSiteSites b).pos (p 1) +
      (jointSiteSites b).pos (p 2))) ≤ ∑ r, ∑ r', enorm4 ((jointSiteSites b).pos (p r) - (jointSiteSites b).pos (p r')) := by
  set q := fun r => (jointSiteSites b).pos (p r)
  have e : q a - (1 / 3 : ℝ) • (q 0 + q 1 + q 2) = (1 / 3 : ℝ) • ((q a - q 0) + (q a - q 1) + (q a - q 2)) := by
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [e, YMFlow.Lib.Misc.enorm4_smul (by norm_num)]
  have h1 := YMFlow.Lib.Taylor.enorm4_add_le (q a - q 0 + (q a - q 1)) (q a - q 2)
  have h2 := YMFlow.Lib.Taylor.enorm4_add_le (q a - q 0) (q a - q 1)
  have hs : ∀ r', enorm4 (q a - q r') ≤ ∑ r', enorm4 (q a - q r') := fun r' =>
    Finset.single_le_sum (f := fun r' => enorm4 (q a - q r')) (fun _ _ => YMFlow.Lib.Misc.enorm4_nonneg _) (Finset.mem_univ r')
  have ha : ∑ r', enorm4 (q a - q r') ≤ ∑ r, ∑ r', enorm4 (q r - q r') :=
    Finset.single_le_sum (f := fun r => ∑ r', enorm4 (q r - q r')) (fun _ _ => Finset.sum_nonneg fun _ _ => YMFlow.Lib.Misc.enorm4_nonneg _)
      (Finset.mem_univ a)
  linarith [hs 0, hs 1, hs 2]

theorem lk_le {b : ℕ} (a : Fin 3) (s : I6 → JSlot N) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : enorm4 ((jointSiteSites b).pos (s (.inl a)).1 - (jointSiteSites b).pos (s (.inr a)).1) ≤
      ρ + dia (jointSiteSites b) (fun r => s (.inl r)) + dia (jointSiteSites b) fun r => s (.inr r)) : lk b a s ≤ ρ := by
  unfold lk
  exact max_le hρ (by linarith)

variable {χ : ℝ → ℝ} {R : ℝ} {b : ℕ}

/-- **The weight of the ghost graph.** -/
theorem wL_ok (hχ : IsCutoff χ) (hR : 2 ≤ R) :
    (∀ s, |wL b (chiR χ R) s| ≤ 1) ∧ ∀ s : I6 → JSlot N, wL b (chiR χ R) (fun r => (s r).1) ≠ 0 → lk b 0 s ≤ 2 * R := by
  have hc := isCut_chi hχ hR
  refine ⟨fun s => hc.le _, fun s hs => lk_le 0 s (by linarith) ?_⟩
  have h1 : enorm4 ((jointSiteSites b).pos (s (.inl 0)).1 - (jointSiteSites b).pos (s (.inr 0)).1) ≤ 2 * R :=
    not_lt.1 fun h => hs (hc.zero _ h)
  linarith [dia_nonneg (jointSiteSites b) (fun r => s (.inl r)), dia_nonneg (jointSiteSites b) fun r => s (.inr r)]

/-- **The weight of the cubic graph.** -/
theorem wC_ok (hχ : IsCutoff χ) (hR : 2 ≤ R) :
    (∀ s, |wC b (chiR χ R) s| ≤ 1) ∧ ∀ s : I6 → JSlot N, wC b (chiR χ R) (fun r => (s r).1) ≠ 0 → lk b 0 s ≤ 2 * R := by
  have hc := isCut_chi hχ hR
  refine ⟨fun s => hc.le _, fun s hs => lk_le 0 s (by linarith) ?_⟩
  set p := fun r => (s (.inl r)).1
  set p' := fun r => (s (.inr r)).1
  set c := (1 / 3 : ℝ) • ((jointSiteSites b).pos (p 0) + (jointSiteSites b).pos (p 1) + (jointSiteSites b).pos (p 2))
  set c' := (1 / 3 : ℝ) • ((jointSiteSites b).pos (p' 0) + (jointSiteSites b).pos (p' 1) + (jointSiteSites b).pos (p' 2))
  have h1 : enorm4 (c - c') ≤ 2 * R := not_lt.1 fun h => hs (hc.zero _ h)
  have h2 := near_centre (b := b) p 0
  have h3 := near_centre (b := b) p' 0
  have t1 := enorm4_tri ((jointSiteSites b).pos (p 0)) c ((jointSiteSites b).pos (p' 0))
  have t2 := enorm4_tri c c' ((jointSiteSites b).pos (p' 0))
  rw [YMFlow.Lib.Misc.enorm4_sub_comm] at h3
  have d1 : dia (jointSiteSites b) (fun r => s (.inl r)) =
      ∑ r, ∑ r', enorm4 ((jointSiteSites b).pos (p r) - (jointSiteSites b).pos (p r')) := rfl
  have d2 : dia (jointSiteSites b) (fun r => s (.inr r)) =
      ∑ r, ∑ r', enorm4 ((jointSiteSites b).pos (p' r) - (jointSiteSites b).pos (p' r')) := rfl
  rw [d1, d2]
  linarith

end YMFlow.M3.Proofs.Compare
