module

public import Phi44Eps.Proofs.S10.Compare.State
import Phi44Eps.Proofs.S10.Calculus.Norms

/-!
# The differences of the quantities of two late laws

Paper `paper/phi44eps.tex`, lines 3680–3690 and 3700–3746 (the "degrees" in the proof of Proposition 10.5). For two families of late laws the differences of `ρ, η, gσ, g, μ₂, F₄, F₆, β, e` have the degrees that the product rule
gives, if the differences of `y`, `P`, `μ₂`, `μ₃`, `μ₄`, `E₄`, `E₆` have theirs.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

variable {ι : Type*} {C : ℝ≥0∞} {e s N : ι → ℝ≥0∞} {a b t : ι → ℝ} {L L' : ι → LateData} {i k r m : ℕ}

/-- Two families of late laws with the same constant. -/
structure IsPair (C : ℝ≥0∞) (e s : ι → ℝ≥0∞) (a b t : ι → ℝ) (L L' : ι → LateData) : Prop where
  ne_top : C ≠ ⊤
  e_le : ∀ j, e j ≤ 1
  s_le : ∀ j, s j ≤ 1
  fst : ∀ j, IsLate C (e j) (s j) (a j) (b j) (t j) (L j)
  snd : ∀ j, IsLate C (e j) (s j) (a j) (b j) (t j) (L' j)

theorem CloseNum.congr {u u' v v' : ι → ℝ} (h : CloseNum e N i k u u') (h1 : ∀ j, v j = u j) (h2 : ∀ j, v' j = u' j) : CloseNum e N i k v v' := by
  rwa [show v = u from funext h1, show v' = u' from funext h2]

theorem CloseConfig.congr {μ μ' ν ν' : ι → SignedMeasure (Fin m → Space)} (h : CloseConfig e N i k μ μ') (h1 : ∀ j, ν j = μ j) (h2 : ∀ j, ν' j = μ' j) : CloseConfig e N i k ν ν' := by
  rwa [show ν = μ from funext h1, show ν' = μ' from funext h2]

namespace IsPair

section Near

private theorem size_near (h : IsPair C e s a b t L L') {D : ℝ≥0∞} (hi : i ≤ 2) (j : ι) {x y z : ℝ≥0∞} (hx : x ≤ y + z) (hy : y ≤ C * (e j ^ 2 * s j)) (hz : z ≤ D * e j ^ i) : x ≤ (C + D) * e j ^ i := by
  refine hx.trans ((add_le_add (hy.trans (mul_le_mul' le_rfl ?_)) hz).trans_eq (add_mul _ _ _).symm)
  calc e j ^ 2 * s j ≤ e j ^ i * 1 := mul_le_mul' (pow_le_pow_right_of_le_one' (h.e_le j) hi) (h.s_le j)
    _ = e j ^ i := mul_one _

private theorem error_near (h : IsPair C e s a b t L L') (hs : ∀ j, s j ≤ N j) {D : ℝ≥0∞} (hk : k ≤ 2) (j : ι) {y : ℝ≥0∞} (hy : y ≤ C * (e j ^ 2 * s j)) : y ≤ (C + D) * (e j ^ k * N j) :=
  hy.trans (mul_le_mul' le_self_add (mul_le_mul' (pow_le_pow_right_of_le_one' (h.e_le j) hk) (hs j)))

theorem num_near (h : IsPair C e s a b t L L') (hs : ∀ j, s j ≤ N j) {u u' v v' : ι → ℝ} (hv : CloseNum e N i k v v') (hi : i ≤ 2) (hk : k ≤ 2)
    (h1 : ∀ j, ‖u j - v j‖ₑ ≤ C * (e j ^ 2 * s j)) (h2 : ∀ j, ‖u' j - v' j‖ₑ ≤ C * (e j ^ 2 * s j)) : CloseNum e N i k u u' := by
  obtain ⟨D, hD, hv'⟩ := id hv
  have hsz (x y : ℝ) : ‖x‖ₑ ≤ ‖x - y‖ₑ + ‖y‖ₑ := by simpa using enorm_add_le (x - y) y
  exact hv.near (C := C + D) (ENNReal.add_ne_top.2 ⟨h.ne_top, hD⟩) (fun j => h.size_near hi j (hsz _ _) (h1 j) (hv' j).1) (fun j => h.size_near hi j (hsz _ _) (h2 j) (hv' j).2.1)
    (fun j => h.error_near hs hk j (h1 j)) fun j => h.error_near hs hk j (h2 j)

theorem config_near (h : IsPair C e s a b t L L') (hs : ∀ j, s j ≤ N j) (hm : 1 ≤ m) {μ μ' ν ν' : ι → SignedMeasure (Fin m → Space)} (hν : CloseConfig e N i k ν ν') (hi : i ≤ 2) (hk : k ≤ 2)
    (h1 : ∀ j, configNorm (μ j - ν j) ≤ C * (e j ^ 2 * s j)) (h2 : ∀ j, configNorm (μ' j - ν' j) ≤ C * (e j ^ 2 * s j)) : CloseConfig e N i k μ μ' := by
  obtain ⟨D, hD, hv'⟩ := id hν
  exact hν.near hm (C := C + D) (ENNReal.add_ne_top.2 ⟨h.ne_top, hD⟩) (fun j => h.size_near hi j (configNorm_le_of_sub hm _ _) (h1 j) (hv' j).1)
    (fun j => h.size_near hi j (configNorm_le_of_sub hm _ _) (h2 j) (hv' j).2.1) (fun j => h.error_near hs hk j (h1 j)) fun j => h.error_near hs hk j (h2 j)

end Near

/-! ### The numbers -/

theorem close_a (h : IsPair C e s a b t L L') (k : ℕ) : CloseNum e N 0 k a a := CloseNum.const N h.ne_top (fun j => (h.fst j).a_le) k

theorem close_x (h : IsPair C e s a b t L L') (hy : CloseNum e N 0 0 (fun j => (L j).y) fun j => (L' j).y) : CloseNum e N 0 0 (fun j => (L j).x) fun j => (L' j).x :=
  ((CloseNum.const N h.ne_top (fun j => (h.fst j).b_le) 0).mul h.e_le hy le_rfl le_rfl le_rfl).congr (fun j => (h.fst j).x_eq) fun j => (h.snd j).x_eq

/-- A constant factor. -/
theorem close_const (c : ℝ) (k : ℕ) : CloseNum e N 0 k (fun _ => c) fun _ => c := CloseNum.const N (enorm_ne_top (x := c)) (fun _ => le_rfl) k

theorem close_const_mul (h : IsPair C e s a b t L L') (c : ℝ) {u u' : ι → ℝ} (hu : CloseNum e N i k u u') : CloseNum e N i k (fun j => c * u j) fun j => c * u' j :=
  (close_const c k).mul h.e_le hu (by omega) (by omega) (by omega)

theorem close_ay (h : IsPair C e s a b t L L') (hy : CloseNum e N 0 0 (fun j => (L j).y) fun j => (L' j).y) : CloseNum e N 0 0 (fun j => a j * (L j).y) fun j => a j * (L' j).y :=
  (h.close_a 0).mul h.e_le hy le_rfl le_rfl le_rfl

theorem close_ayx (h : IsPair C e s a b t L L') (hy : CloseNum e N 0 0 (fun j => (L j).y) fun j => (L' j).y) :
    CloseNum e N 0 0 (fun j => a j * (L j).y * (L j).x) fun j => a j * (L' j).y * (L' j).x :=
  (h.close_ay hy).mul h.e_le (h.close_x hy) le_rfl le_rfl le_rfl

theorem close_ayxx (h : IsPair C e s a b t L L') (hy : CloseNum e N 0 0 (fun j => (L j).y) fun j => (L' j).y) :
    CloseNum e N 0 0 (fun j => a j * (L j).y * (L j).x ^ 2) fun j => a j * (L' j).y * (L' j).x ^ 2 :=
  ((h.close_ayx hy).mul h.e_le (h.close_x hy) le_rfl le_rfl le_rfl).congr (fun j => by ring) fun j => by ring

theorem close_rho (h : IsPair C e s a b t L L') (hs : ∀ j, s j ≤ N j) (hy : CloseNum e N 0 0 (fun j => (L j).y) fun j => (L' j).y) (hr : r ≤ 1)
    (hM : CloseConfig e N 1 r (fun j => (L j).M2) fun j => (L' j).M2) : CloseNum e N 1 r (fun j => (L j).rho) fun j => (L' j).rho := by
  refine h.num_near hs (((h.close_const_mul (1 / 2) (h.close_ayxx hy)).mul h.e_le ((hM.contact (by norm_num)).mass (by norm_num)) (n := 1) (r := r) (by omega) (by omega) (by omega)).congr
    (v := fun j => a j * (L j).y * (L j).x ^ 2 / 2 * contact (L j).M2 Set.univ) (v' := fun j => a j * (L' j).y * (L' j).x ^ 2 / 2 * contact (L' j).M2 Set.univ)
    (fun j => by ring) fun j => by ring) (by omega) (by omega) (fun j => (h.fst j).rho_eq) fun j => (h.snd j).rho_eq

theorem close_tau (h : IsPair C e s a b t L L') (hs : ∀ j, s j ≤ N j) (hy : CloseNum e N 0 0 (fun j => (L j).y) fun j => (L' j).y) (hr : r ≤ 2)
    (hM : CloseConfig e N 2 r (fun j => (L j).M3) fun j => (L' j).M3) : CloseNum e N 2 r (fun j => (L j).tau) fun j => (L' j).tau := by
  refine h.num_near hs (((h.close_const_mul (1 / 12) (h.close_ayx hy)).mul h.e_le ((hM.contact (by norm_num)).mass (by norm_num)) (n := 2) (r := r) (by omega) (by omega) (by omega)).congr
    (v := fun j => a j * (L j).y * (L j).x / 12 * contact (L j).M3 Set.univ) (v' := fun j => a j * (L' j).y * (L' j).x / 12 * contact (L' j).M3 Set.univ)
    (fun j => by ring) fun j => by ring) (by omega) (by omega) (fun j => (h.fst j).tau_eq) fun j => (h.snd j).tau_eq

theorem close_g (h : IsPair C e s a b t L L') (hM : CloseConfig e N 1 r (fun j => (L j).M2) fun j => (L' j).M2) : CloseNum e N 1 r (fun j => (L j).g) fun j => (L' j).g :=
  (h.close_const_mul (1 / 6) (hM.mass (by norm_num))).congr (fun j => by rw [(h.fst j).g_eq]; ring) fun j => by rw [(h.snd j).g_eq]; ring

/-! ### Trees -/

theorem close_eta_law (h : IsPair C e s a b t L L') (he : CloseConfig e N 1 r (fun j => (L j).eta.map displacementConfig) fun j => (L' j).eta.map displacementConfig) :
    CloseLaw e N 1 r (fun j => (L j).eta) fun j => (L' j).eta := by
  obtain ⟨D, hD, he⟩ := he
  refine ⟨C + D, ENNReal.add_ne_top.2 ⟨h.ne_top, hD⟩, fun j => ⟨?_, ?_, ?_⟩⟩
  · rw [pow_one]; exact (h.fst j).eta_one.trans (mul_le_mul' le_self_add le_rfl)
  · rw [pow_one]; exact (h.snd j).eta_one.trans (mul_le_mul' le_self_add le_rfl)
  · rw [displacementNorm_sub_eq]
    exact (he j).2.2.trans (mul_le_mul' (le_add_of_nonneg_left zero_le) le_rfl)

theorem close_law_config {η η' : ι → SignedMeasure Space} (h : CloseLaw e N i k η η') :
    CloseConfig e N i k (fun j => (η j).map displacementConfig) fun j => (η' j).map displacementConfig := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨K, hK⟩ := kernelCalculusNorms 2 (by norm_num)
  have hb (j : ι) {ξ : SignedMeasure Space} (hξ : dOne ξ ≤ D * e j ^ i) : configNorm (ξ.map displacementConfig) ≤ (ENNReal.ofReal K * D + D) * e j ^ i := by
    refine (hK _).2.trans ((mul_le_mul' le_rfl ((cOne_displacement_le ξ).trans hξ)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul' le_self_add le_rfl
  refine ⟨ENNReal.ofReal K * D + D, by finiteness, fun j => ⟨hb j (h j).1, hb j (h j).2.1, ?_⟩⟩
  rw [← displacementNorm_sub_eq]
  exact (h j).2.2.trans (mul_le_mul' (le_add_of_nonneg_left zero_le) le_rfl)

theorem close_eta (h : IsPair C e s a b t L L') (hs : ∀ j, s j ≤ N j) (hy : CloseNum e N 0 0 (fun j => (L j).y) fun j => (L' j).y)
    (hP : CloseLaw e N 0 0 (fun j => (L j).P) fun j => (L' j).P) (hr : r ≤ 1) (hM : CloseConfig e N 1 r (fun j => (L j).M2) fun j => (L' j).M2) :
    CloseLaw e N 1 r (fun j => (L j).eta) fun j => (L' j).eta := by
  refine h.close_eta_law (h.config_near hs (by norm_num) (i := 1) (k := r) (ν := fun j => (L j).etaModel (a j)) (ν' := fun j => (L' j).etaModel (a j)) ?_ (by omega) (by omega)
    (fun j => (h.fst j).eta_eq) fun j => (h.snd j).eta_eq)
  refine CloseConfig.sub (by norm_num) ((close_law_config hP).smul h.e_le (by norm_num) (h.close_rho hs hy hr hM) (by omega) (by omega) (by omega)) ?_
  exact ((hM.contact (by norm_num)).smul h.e_le (by norm_num) (h.close_const_mul (1 / 2) (h.close_ayxx hy)) (n := 1) (r := r) (by omega) (by omega) (by omega)).congr
    (fun j => by congr 1; ring) fun j => by congr 1; ring

theorem close_quarticT (h : IsPair C e s a b t L L') (hP : CloseLaw e N 0 0 (fun j => (L j).P) fun j => (L' j).P) :
    CloseConfig e N 0 0 (fun j => quarticT (L j).P) fun j => quarticT (L' j).P :=
  CloseConfig.tree h.e_le (by norm_num) (fun i : Fin 4 => {i}) (fun _ => singleton_nonempty _) (η := fun _ j => (L j).P) (η' := fun _ j => (L' j).P) (a := fun _ => 0) (d := fun _ => 0)
    (fun _ => hP) (by simp) fun x => by omega

private theorem close_update {p : ℕ} (hP : CloseLaw e N 0 0 (fun j => (L j).P) fun j => (L' j).P) (hη : CloseLaw e N 1 r (fun j => (L j).eta) fun j => (L' j).eta) (x y : Fin p) :
    CloseLaw e N (if y = x then 1 else 0) (if y = x then r else 0) (fun j => Function.update (fun _ => (L j).P) x (L j).eta y) fun j => Function.update (fun _ => (L' j).P) x (L' j).eta y := by
  by_cases hxy : y = x
  · subst hxy; simpa only [Function.update_self, ite_true] using hη
  · simpa only [Function.update_of_ne hxy, hxy, ite_false] using hP

private theorem le_degree {p : ℕ} (hr : r ≤ 1) (x y : Fin p) : r ≤ (if y = x then r else 0) + ∑ z, if z = y then 0 else if z = x then 1 else 0 := by
  by_cases hxy : y = x
  · simp [hxy]
  · refine hr.trans (le_add_left ?_)
    have h := Finset.single_le_sum (f := fun z => if z = y then 0 else if z = x then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ x)
    simpa [Ne.symm hxy] using h

theorem close_quarticD (h : IsPair C e s a b t L L') (hP : CloseLaw e N 0 0 (fun j => (L j).P) fun j => (L' j).P) (hr : r ≤ 1)
    (hη : CloseLaw e N 1 r (fun j => (L j).eta) fun j => (L' j).eta) : CloseConfig e N 1 r (fun j => quarticD (L j).P (L j).eta) fun j => quarticD (L' j).P (L' j).eta :=
  CloseConfig.sum (by norm_num) univ fun x _ => CloseConfig.tree h.e_le (by norm_num) (fun i : Fin 4 => {i}) (fun _ => singleton_nonempty _)
    (η := fun y j => Function.update (fun _ => (L j).P) x (L j).eta y) (η' := fun y j => Function.update (fun _ => (L' j).P) x (L' j).eta y)
    (fun y => close_update hP hη x y) (by simp) fun y => le_degree hr x y

theorem split_nonempty {B : Finset (Fin 6)} (hB : B ∈ tripleSplits) : B.Nonempty ∧ Bᶜ.Nonempty := by
  have h3 : #B = 3 := by simpa [tripleSplits] using (mem_filter.1 hB).2.1
  have h4 : #Bᶜ = 3 := by rw [card_compl, h3]; rfl
  exact ⟨card_pos.1 (by omega), card_pos.1 (by omega)⟩

private theorem close_pair (h : IsPair C e s a b t L L') {B : Finset (Fin 6)} (hB : B ∈ tripleSplits) {ζ ζ' : ι → SignedMeasure Space} {η η' : Fin 6 → ι → SignedMeasure Space} {a₀ d₀ : ℕ} {a₁ d₁ : Fin 6 → ℕ}
    (hζ : CloseLaw e N a₀ d₀ ζ ζ') (hη : ∀ x, CloseLaw e N (a₁ x) (d₁ x) (η x) (η' x)) (hn : i ≤ a₀ + ∑ x, a₁ x) (h0 : k ≤ d₀ + ∑ x, a₁ x)
    (h1 : ∀ x, k ≤ d₁ x + (a₀ + ∑ y, if y = x then 0 else a₁ y)) : CloseConfig e N i k (fun j => pair6 B (ζ j) fun x => η x j) fun j => pair6 B (ζ' j) fun x => η' x j := by
  have h2 := CloseConfig.tree h.e_le (by norm_num) (Fin.cons (α := fun _ => Finset (Fin 6)) Bᶜ fun i => {i})
    (fun x => by refine Fin.cases ?_ (fun y => ?_) x; exacts [(split_nonempty hB).2, singleton_nonempty _])
    (η := Fin.cons (α := fun _ => ι → SignedMeasure Space) ζ η) (η' := Fin.cons (α := fun _ => ι → SignedMeasure Space) ζ' η')
    (a := Fin.cons (α := fun _ => ℕ) a₀ a₁) (d := Fin.cons (α := fun _ => ℕ) d₀ d₁) (n := i) (r := k)
    (fun x => by refine Fin.cases ?_ (fun y => ?_) x; exacts [hζ, hη y]) (by simpa [Fin.sum_univ_succ] using hn)
    fun x => by
      refine Fin.cases ?_ (fun y => ?_) x
      · simpa [Fin.sum_univ_succ, Fin.succ_ne_zero] using h0
      · simpa [Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm] using h1 y
  refine h2.congr (fun j => ?_) fun j => ?_
  · unfold pair6
    congr 1
    funext x
    refine Fin.cases ?_ (fun y => ?_) x <;> simp only [Fin.cons_zero, Fin.cons_succ]
  · unfold pair6
    congr 1
    funext x
    refine Fin.cases ?_ (fun y => ?_) x <;> simp only [Fin.cons_zero, Fin.cons_succ]

theorem close_sexticT (h : IsPair C e s a b t L L') (hP : CloseLaw e N 0 0 (fun j => (L j).P) fun j => (L' j).P) {B : Finset (Fin 6)} (hB : B ∈ tripleSplits) :
    CloseConfig e N 0 0 (fun j => sexticT (L j).P B) fun j => sexticT (L' j).P B :=
  h.close_pair hB hP (η := fun _ j => (L j).P) (η' := fun _ j => (L' j).P) (a₁ := fun _ => 0) (d₁ := fun _ => 0) (fun _ => hP) (by simp) (by simp) fun x => by simp

theorem close_sexticD (h : IsPair C e s a b t L L') (hP : CloseLaw e N 0 0 (fun j => (L j).P) fun j => (L' j).P) (hr : r ≤ 1)
    (hη : CloseLaw e N 1 r (fun j => (L j).eta) fun j => (L' j).eta) {B : Finset (Fin 6)} (hB : B ∈ tripleSplits) :
    CloseConfig e N 1 r (fun j => sexticD (L j).P (L j).eta B) fun j => sexticD (L' j).P (L' j).eta B := by
  refine CloseConfig.add (by norm_num) ?_ (CloseConfig.sum (by norm_num) univ fun x _ => ?_)
  · exact h.close_pair hB hη (η := fun _ j => (L j).P) (η' := fun _ j => (L' j).P) (a₁ := fun _ => 0) (d₁ := fun _ => 0) (fun _ => hP) (by simp) (by simp) fun x => by simpa using hr
  · refine h.close_pair hB hP (η := fun y j => Function.update (fun _ => (L j).P) x (L j).eta y) (η' := fun y j => Function.update (fun _ => (L' j).P) x (L' j).eta y)
      (fun y => close_update hP hη x y) (by simp) (by simpa using hr) fun y => ?_
    rw [zero_add]
    exact le_degree hr x y

/-! ### The leading term of `μ₂`, and the forcings -/

theorem close_M2 (h : IsPair C e s a b t L L') (hs : ∀ j, s j ≤ N j) (hP : CloseLaw e N 0 0 (fun j => (L j).P) fun j => (L' j).P) (hr : r ≤ 1)
    (hg : CloseNum e N 1 r (fun j => (L j).g) fun j => (L' j).g) (hE : CloseConfig e N 1 r (fun j => (L j).E4) fun j => (L' j).E4) :
    CloseConfig e N 1 r (fun j => (L j).M2) fun j => (L' j).M2 := by
  have hz (L : LateData) (h0 : configNorm (L.E4 - (L.M2 - (6 * L.g) • quarticT L.P)) = 0) (x : ℝ≥0∞) : configNorm (L.M2 - (L.E4 + (6 * L.g) • quarticT L.P)) ≤ x := by
    rw [← configNorm_neg, show -(L.M2 - (L.E4 + (6 * L.g) • quarticT L.P)) = L.E4 - (L.M2 - (6 * L.g) • quarticT L.P) by abel, h0]
    exact zero_le
  refine h.config_near hs (by norm_num) (hE.add (by norm_num) ((h.close_quarticT hP).smul h.e_le (by norm_num) (h.close_const_mul 6 hg) (by omega) (by omega) (by omega))) (by omega) (by omega)
    (fun j => hz _ (h.fst j).E4_eq _) fun j => hz _ (h.snd j).E4_eq _

theorem close_F4 (h : IsPair C e s a b t L L') (hs : ∀ j, s j ≤ N j) (hy : CloseNum e N 0 0 (fun j => (L j).y) fun j => (L' j).y) (hP : CloseLaw e N 0 0 (fun j => (L j).P) fun j => (L' j).P)
    (hM2 : CloseConfig e N 1 0 (fun j => (L j).M2) fun j => (L' j).M2) (hM3 : CloseConfig e N 2 1 (fun j => (L j).M3) fun j => (L' j).M3) :
    CloseConfig e N 2 1 (fun j => (L j).F4) fun j => (L' j).F4 := by
  refine h.config_near hs (by norm_num) (i := 2) (k := 1) (ν := fun j => (L j).quarticModel (a j)) (ν' := fun j => (L' j).quarticModel (a j)) ?_ le_rfl (by norm_num)
    (fun j => (h.fst j).F4_eq) fun j => (h.snd j).F4_eq
  refine CloseConfig.sub (by norm_num) (CloseConfig.sub (by norm_num) ?_ ?_) ?_
  · exact (h.close_quarticT hP).smul h.e_le (by norm_num) (h.close_const_mul 6 (h.close_tau hs hy (by norm_num) hM3)) (by norm_num) (by norm_num) (by norm_num)
  · exact ((hM3.contact (by norm_num)).smul h.e_le (by norm_num) (h.close_const_mul (1 / 2) (h.close_ayx hy)) (n := 2) (r := 1) (by norm_num) (by norm_num) (by norm_num)).congr
      (fun j => by congr 1; ring) fun j => by congr 1; ring
  · exact (h.close_quarticD hP (by norm_num) (h.close_eta hs hy hP (by norm_num) hM2)).smul h.e_le (by norm_num) (h.close_const_mul 6 (h.close_g hM2)) (by norm_num) (by norm_num) (by norm_num)

end IsPair

end Phi44Eps.Proofs.Compare
