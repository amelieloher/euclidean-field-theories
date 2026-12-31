module

public import YMFlow.M456.Proofs.QuadTransfer.Word

/-!
# l.quadtransfer: real linear combinations of words

`wsf ws = Σ c · wfun w` for a list `ws` of pairs `(c, w)`. The frame derivative along `u_a` at `a.1` is
`wsf (dWS a ws)`, smoothness, `|wsf ws| ≤ K₀ · mass ws`, and the sum over all frame directions of the masses
of the derivatives is at most `c_U n · mass ws` for words with at most `n` link letters, so that sums over all
links of the first and second frame derivatives are bounded independently of the size of the torus.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow

variable {N : ℕ} {ι : Type}

/-- `Σ c · Re tr (weval w V)` over the pairs `(c, w)`. -/
def wsf (ws : List (ℝ × List (Letter ι N))) (V : ι → SU N) : ℝ := (ws.map fun p => p.1 * wfun p.2 V).sum

/-- `Σ |c| · cnorm w`. -/
def mass (ws : List (ℝ × List (Letter ι N))) : ℝ := (ws.map fun p => |p.1| * cnorm p.2).sum

/-- All words have at most `n` link letters. -/
def NlkLe (n : ℕ) (ws : List (ℝ × List (Letter ι N))) : Prop := ∀ p ∈ ws, nlk p.2 ≤ n

/-- All link letters lie in the set `S`. -/
def LettersIn (S : Set ι) (w : List (Letter ι N)) : Prop := ∀ e s, Letter.lnk e s ∈ w → e ∈ S

/-- All link letters of all words lie in `S`. -/
def WSIn (S : Set ι) (ws : List (ℝ × List (Letter ι N))) : Prop := ∀ p ∈ ws, LettersIn S p.2

theorem wsf_cons (p : ℝ × List (Letter ι N)) (ws : List (ℝ × List (Letter ι N))) (V : ι → SU N) :
    wsf (p :: ws) V = p.1 * wfun p.2 V + wsf ws V := by simp [wsf]

theorem wsf_append (ws ws' : List (ℝ × List (Letter ι N))) (V : ι → SU N) :
    wsf (ws ++ ws') V = wsf ws V + wsf ws' V := by simp [wsf, List.sum_append]

theorem abs_wsf_le (ws : List (ℝ × List (Letter ι N))) (V : ι → SU N) : |wsf ws V| ≤ cK0 N * mass ws := by
  induction ws with
  | nil => simp [wsf, mass]
  | cons p ws ih =>
    rw [wsf_cons]
    have h1 : |p.1 * wfun p.2 V| ≤ |p.1| * (cK0 N * cnorm p.2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_wfun_le _ _) (abs_nonneg _)
    have : mass (p :: ws) = |p.1| * cnorm p.2 + mass ws := by simp [mass]
    rw [this]
    calc |p.1 * wfun p.2 V + wsf ws V| ≤ |p.1 * wfun p.2 V| + |wsf ws V| := abs_add_le _ _
      _ ≤ _ := by nlinarith [abs_nonneg p.1, cnorm_nonneg p.2, cK0_nonneg N]

theorem isSmooth_wsf [Fintype ι] (ws : List (ℝ × List (Letter ι N))) : HS.IsSmooth (wsf ws) := by
  induction ws with
  | nil => exact YMFlow.Lib.Haar.isSmooth_const 0
  | cons p ws ih =>
    have e : wsf (p :: ws) = fun V => p.1 * wfun p.2 V + wsf ws V := funext fun V => wsf_cons p ws V
    rw [e]
    exact YMFlow.Lib.Haar.isSmooth_add
      (YMFlow.Lib.Haar.isSmooth_mul (YMFlow.Lib.Haar.isSmooth_const _) (isSmooth_wfun _)) ih

variable [DecidableEq ι]

/-- The derivative word sum along `u_a` at the link `a.1`. -/
def dWS (a : HS.VecIdx ι N) (ws : List (ℝ × List (Letter ι N))) : List (ℝ × List (Letter ι N)) :=
  ws.flatMap fun p => (dW a p.2).map fun w' => (p.1, w')

omit [DecidableEq ι] in
theorem wsf_pair_map (c : ℝ) (us : List (List (Letter ι N))) (V : ι → SU N) :
    wsf (us.map fun w' => (c, w')) V = c * wsumR us V := by
  induction us with
  | nil => simp [wsf, wsumR]
  | cons u us ih =>
    simp only [List.map_cons, wsf_cons] at ih ⊢
    rw [ih]
    simp [wsumR, mul_add]

theorem hasDerivAt_wsf (a : HS.VecIdx ι N) (V : ι → SU N) (ws : List (ℝ × List (Letter ι N))) :
    HasDerivAt (fun t : ℝ => wsf ws (HS.expMul (t • HS.basisAt a) V)) (wsf (dWS a ws) V) 0 := by
  induction ws with
  | nil => simpa [wsf, dWS] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | cons p ws ih =>
    have h := ((hasDerivAt_wfun a V p.2).const_mul p.1).add ih
    simp only [wsf_cons]
    refine h.congr_deriv ?_
    simp only [dWS, List.flatMap_cons, wsf_append, wsf_pair_map]

theorem vDeriv_wsf (a : HS.VecIdx ι N) (V : ι → SU N) (ws : List (ℝ × List (Letter ι N))) :
    HS.vDeriv (wsf ws) V (HS.basisAt a) = wsf (dWS a ws) V :=
  (hasDerivAt_wsf a V ws).deriv

theorem nlkLe_dWS {n : ℕ} {ws : List (ℝ × List (Letter ι N))} (h : NlkLe n ws) (a : HS.VecIdx ι N) :
    NlkLe n (dWS a ws) := by
  intro q hq
  simp only [dWS, List.mem_flatMap, List.mem_map] at hq
  obtain ⟨p, hp, w', hw', rfl⟩ := hq
  rw [(dW_spec a p.2 w' hw').2]
  exact h p hp

theorem dW_eq_nil {S : Set ι} {w : List (Letter ι N)} (h : LettersIn S w) {a : HS.VecIdx ι N}
    (ha : a.1 ∉ S) : dW a w = [] := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    have hw : LettersIn S w := fun e s he => h e s (List.mem_cons_of_mem _ he)
    have hl : dLet a l = [] := by
      cases l with
      | cst M => rfl
      | lnk e s =>
        have he : e ∈ S := h e s (List.mem_cons_self ..)
        have hne : e ≠ a.1 := fun h' => ha (h' ▸ he)
        cases s <;> simp [dLet, hne]
    show (dLet a l).map (· ++ w) ++ (dW a w).map (l :: ·) = []
    rw [hl, ih hw]
    rfl

theorem dWS_eq_nil {S : Set ι} {ws : List (ℝ × List (Letter ι N))} (h : WSIn S ws) {a : HS.VecIdx ι N}
    (ha : a.1 ∉ S) : dWS a ws = [] := by
  simp only [dWS, List.flatMap_eq_nil_iff, List.map_eq_nil_iff]
  exact fun p hp => dW_eq_nil (h p hp) ha

/-! ## Counting the derivative words -/

/-- The number of link letters at the link `e`. -/
def occ (e : ι) : List (Letter ι N) → ℕ
  | [] => 0
  | .lnk e' _ :: w => (if e' = e then 1 else 0) + occ e w
  | .cst _ :: w => occ e w

theorem length_dW (a : HS.VecIdx ι N) (w : List (Letter ι N)) : (dW a w).length = occ a.1 w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    show ((dLet a l).map (· ++ w) ++ (dW a w).map (l :: ·)).length = _
    rw [List.length_append, List.length_map, List.length_map, ih]
    cases l with
    | cst M => simp [dLet, occ]
    | lnk e s => cases s <;> by_cases h : e = a.1 <;> simp [dLet, occ, h]

theorem sum_occ [Fintype ι] (w : List (Letter ι N)) : ∑ e, occ e w = nlk w := by
  induction w with
  | nil => simp [occ, nlk]
  | cons l w ih =>
    cases l with
    | cst M => simpa [occ, nlk] using ih
    | lnk e s =>
      simp only [occ, nlk, Finset.sum_add_distrib, ih]
      simp [add_comm]

omit [DecidableEq ι] in
theorem mass_pair_map (c : ℝ) (us : List (List (Letter ι N))) :
    mass (us.map fun w' => (c, w')) = |c| * (us.map cnorm).sum := by
  induction us with
  | nil => simp [mass]
  | cons u us ih =>
    simp only [List.map_cons, mass, List.sum_cons] at ih ⊢
    rw [ih]; ring

theorem sum_cnorm_dW (a : HS.VecIdx ι N) (w : List (Letter ι N)) :
    ((dW a w).map cnorm).sum = ‖(lieBasis N a.2).mat‖ * cnorm w * occ a.1 w := by
  rw [List.map_congr_left (fun w' hw' => (dW_spec a w w' hw').1), List.map_const', List.sum_replicate,
    length_dW, nsmul_eq_mul]
  ring

theorem mass_dWS_cons (a : HS.VecIdx ι N) (p : ℝ × List (Letter ι N)) (ws : List (ℝ × List (Letter ι N))) :
    mass (dWS a (p :: ws)) = |p.1| * (‖(lieBasis N a.2).mat‖ * cnorm p.2 * occ a.1 p.2) + mass (dWS a ws) := by
  have e1 : dWS a (p :: ws) = (dW a p.2).map (fun w' => (p.1, w')) ++ dWS a ws := by
    simp [dWS]
  rw [e1, show ∀ l l' : List (ℝ × List (Letter ι N)), mass (l ++ l') = mass l + mass l' from
    fun l l' => by simp [mass, List.sum_append], mass_pair_map, sum_cnorm_dW]

/-- `c_U = Σ_b ‖u_b‖` (Frobenius norms of the matrices of the basis). -/
def cU (N : ℕ) : ℝ := ∑ b : LieIdx N, ‖(lieBasis N b).mat‖

theorem cU_nonneg (N : ℕ) : 0 ≤ cU N := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem sum_norm_occ [Fintype ι] (w : List (Letter ι N)) :
    ∑ a : HS.VecIdx ι N, ‖(lieBasis N a.2).mat‖ * occ a.1 w = cU N * nlk w := by
  rw [Fintype.sum_prod_type]
  calc ∑ e : ι, ∑ b : LieIdx N, ‖(lieBasis N b).mat‖ * (occ e w : ℝ)
      = ∑ e : ι, cU N * (occ e w : ℝ) := Finset.sum_congr rfl fun e _ => by rw [cU, Finset.sum_mul]
    _ = cU N * nlk w := by
      rw [← Finset.mul_sum]
      congr 1
      exact_mod_cast sum_occ w

/-- **The masses of the derivatives, summed over all frame directions.** -/
theorem sum_mass_dWS [Fintype ι] {n : ℕ} {ws : List (ℝ × List (Letter ι N))} (h : NlkLe n ws) :
    ∑ a : HS.VecIdx ι N, mass (dWS a ws) ≤ cU N * n * mass ws := by
  induction ws with
  | nil => simp [dWS, mass]
  | cons p ws ih =>
    have h' : NlkLe n ws := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp : (nlk p.2 : ℝ) ≤ n := by exact_mod_cast h p (List.mem_cons_self ..)
    simp_rw [mass_dWS_cons]
    rw [Finset.sum_add_distrib]
    have e : ∑ a : HS.VecIdx ι N, |p.1| * (‖(lieBasis N a.2).mat‖ * cnorm p.2 * occ a.1 p.2) =
        |p.1| * cnorm p.2 * (cU N * nlk p.2) := by
      rw [← sum_norm_occ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e]
    have hm : mass (p :: ws) = |p.1| * cnorm p.2 + mass ws := by simp [mass]
    rw [hm]
    have := ih h'
    have h0 : 0 ≤ |p.1| * cnorm p.2 := mul_nonneg (abs_nonneg _) (cnorm_nonneg _)
    have h1 : |p.1| * cnorm p.2 * (cU N * nlk p.2) ≤ |p.1| * cnorm p.2 * (cU N * n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (cU_nonneg N)) h0
    nlinarith

end YMFlow.M456.Proofs.QuadTransfer
