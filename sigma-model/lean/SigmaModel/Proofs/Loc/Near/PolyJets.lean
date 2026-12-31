module

public import SigmaModel.Defs.Loc.Action
public import SigmaModel.Proofs.Loc.ActionDerivative.Output
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Smooth polynomial terms of the frozen exponent in `LocDerivativeNear` (L2890,
L3002 and L3008). The summands use a smooth ambient extension of each unit spin. -/

public section

namespace SigmaModel.LocNear

open LocDerivative ContinuousLinearMap Filter
open scoped Topology

private noncomputable def spinCutoff (n : ℕ) : Amb n → Amb n :=
  fun p => (show ContDiffBump (0 : Amb n) from ⟨1, 2, by norm_num, by norm_num⟩) p • p

private theorem spinCutoff_eq {n : ℕ} (p : Sph n) : spinCutoff n p = (p : Amb n) := by
  unfold spinCutoff
  rw [ContDiffBump.one_of_mem_closedBall, one_smul]
  simp [Metric.mem_closedBall, dist_zero_right]

private theorem spinCutoff_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (spinCutoff n) :=
  contDiff_iff_contDiffAt.mpr fun _ => (ContDiffBump.contDiff _).contDiffAt.smul contDiffAt_id

private theorem spinCutoff_jets (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Amb n), JetBound r (spinCutoff n) p C 1 := by
  let χ : ContDiffBump (0 : Amb n) := ⟨1, 2, by norm_num, by norm_num⟩
  have hK := isCompact_closedBall (0 : Amb n) (2 : ℝ)
  have hcont (j : ℕ) := (spinCutoff_smooth n).continuous_iteratedFDeriv (m := j) (by simp)
  choose C hC using fun j : ℕ => hK.exists_bound_of_continuousOn (hcont j).continuousOn
  refine ⟨1 + ∑ j ∈ Finset.range (r + 1), max (C j) 0, ?_, ?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => le_max_right (C j) 0)
  · intro p j hj
    by_cases hp : p ∈ Metric.closedBall (0 : Amb n) 2
    · rw [one_pow, mul_one]
      exact (hC j p hp).trans ((le_max_left _ _).trans ((Finset.single_le_sum
        (fun k _ => le_max_right (C k) 0) (Finset.mem_range.mpr (by omega))).trans
        (le_add_of_nonneg_left zero_le_one)))
    · have hχ := Metric.isClosed_closedBall.isOpen_compl.mem_nhds hp
      have hz : spinCutoff n =ᶠ[𝓝 p] fun _ => (0 : Amb n) := by
        filter_upwards [hχ] with q hq
        have hzero : χ q = 0 := Function.notMem_support.mp (by
          rw [χ.support_eq]
          exact fun hm => hq (Metric.ball_subset_closedBall hm))
        show χ q • q = 0
        simp [hzero]
      rw [(hz.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j <;> simp <;> positivity

private theorem jet_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} {f g : E → F} {x : E} {a c B : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (h : JetBound r f x a B) (k : JetBound r g x c B) :
    JetBound r (fun y => f y - g y) x (a + c) B := by
  intro j hj
  rw [show (fun y => f y - g y) = f - g from rfl]
  rw [iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  exact (norm_sub_le _ _).trans (by rw [add_mul]; exact add_le_add (h j hj) (k j hj))

private theorem jet_scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n r : ℕ}
    {x : E} {f : E → ℝ} {g : E → Amb n} {a c B D : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (h : JetBound r f x a B) (k : JetBound r g x c D)
    (ha : 0 ≤ a) (_hc : 0 ≤ c) (hB : 0 ≤ B) (_hD : 0 ≤ D) :
    JetBound r (fun y => f y • g y) x (a * c) (B + D) := by
  intro j hj
  let L : ℝ →L[ℝ] Amb n →L[ℝ] Amb n := lsmul ℝ ℝ
  have hL : ‖L‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun c => ?_
    rw [one_mul]
    refine opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    exact norm_smul_le c v
  exact ((L.norm_iteratedFDeriv_le_of_bilinear_of_le_one hf hg x (n := j)
    (by simp) hL)).trans (by
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc
      _ ≤ (j.choose i : ℝ) * (a * B ^ i) * (c * D ^ (j - i)) := by
        gcongr
        · exact h i (hi'.trans hj)
        · exact k (j - i) (by omega)
      _ = _ := by ring)

private theorem jet_dominate {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} {f : E → F} {x : E} {a b B D : ℝ}
    (h : JetBound r f x a B) (hab : a ≤ b) (hB : 0 ≤ B) (hb : 0 ≤ b) (hBD : B ≤ D) :
    JetBound r f x b D := fun j hj =>
  (h j hj).trans (mul_le_mul hab (pow_le_pow_left₀ hB hBD _) (by positivity) hb)

private theorem jet_product {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {r : ℕ} {x : E} {f : ι → E → ℝ} {A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (hj : ∀ i ∈ s, JetBound r (f i) x A B) :
    JetBound r (fun x => ∏ i ∈ s, f i x) x (A ^ s.card) (s.card * B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using JetBound.const (r := r) (x := x) 1 0 (by norm_num)
  | insert j s hjS ih =>
    have hs : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hi := ih hs (fun i hi => hj i (Finset.mem_insert_of_mem hi))
    have hnew := (hj j (Finset.mem_insert_self _ _)).mul hi
      (hf j (Finset.mem_insert_self _ _)) (contDiff_prod hs) ha (by positivity) hb (by positivity)
    simpa [Finset.prod_insert hjS, Finset.card_insert_of_notMem hjS, Nat.cast_add, add_mul,
      add_comm, pow_succ, mul_comm A] using hnew

variable {G : Type} [Fintype G] {n : ℕ}

private noncomputable def siteSpin (x : G) (p : G → Amb n) : Amb n :=
  spinCutoff n (p x)

private theorem siteSpin_smooth (x : G) : ContDiff ℝ (⊤ : ℕ∞) (siteSpin (n := n) x) :=
  (spinCutoff_smooth n).comp (proj x : (G → Amb n) →L[ℝ] Amb n).contDiff

private theorem siteSpin_jet {C : ℝ} {r : ℕ}
    (hC : ∀ q : Amb n, JetBound r (spinCutoff n) q C 1)
    (x : G) (p : G → Amb n) :
    JetBound r (siteSpin x) p C 1 := by
  intro j hj
  let P : (G → Amb n) →L[ℝ] Amb n := proj x
  change ‖iteratedFDeriv ℝ j (spinCutoff n ∘ P) p‖ ≤ _
  rw [P.iteratedFDeriv_comp_right (spinCutoff_smooth n) p (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hP : ‖P‖ ≤ 1 := by
    exact opNorm_le_bound _ zero_le_one fun v => by simpa [P] using norm_le_pi_norm v x
  simpa only [P, proj_apply, one_pow, mul_one] using mul_le_mul (hC (p x) j hj)
    (pow_le_pow_left₀ (norm_nonneg P) hP j) (by positivity)
    ((norm_nonneg _).trans (hC (p x) j hj))

private noncomputable def siteTang (x y : G) (p : G → Amb n) : Amb n :=
  tang (siteSpin x p) (siteSpin y p)

private theorem siteTang_smooth (x y : G) :
    ContDiff ℝ (⊤ : ℕ∞) (siteTang (n := n) x y) :=
  (siteSpin_smooth y).sub (((siteSpin_smooth x).inner ℝ (siteSpin_smooth y)).smul
    (siteSpin_smooth x))

private theorem siteTang_jet {C : ℝ} {r : ℕ} (hC : 1 ≤ C)
    (hj : ∀ q : Amb n, JetBound r (spinCutoff n) q C 1)
    (x y : G) (p : G → Amb n) :
    JetBound r (siteTang x y) p (C + C ^ 3) 3 := by
  have hx := siteSpin_smooth (n := n) x
  have hy := siteSpin_smooth (n := n) y
  have h₁ := siteSpin_jet hj x p
  have h₂ := siteSpin_jet hj y p
  have hi := h₁.inner h₂ hx hy (by linarith) zero_le_one
  have hsmul := jet_scalar (hx.inner ℝ hy) hx hi h₁ (by positivity) (by linarith)
    (by norm_num) zero_le_one
  have hsmul' : JetBound r (fun z => inner ℝ (siteSpin x z) (siteSpin y z) • siteSpin x z)
      p (C ^ 3) 3 := by convert hsmul using 1 <;> ring
  exact jet_sub hy ((hx.inner ℝ hy).smul hx)
    (jet_dominate h₂ le_rfl zero_le_one (by linarith) (by norm_num)) hsmul'

noncomputable def ambientPoly {k : ℕ} (locate : Site 0 0 → G)
    (sym : Finset (Bool × Bool × Bool)) (r : Fin k → Site 0 0 × Site 0 0)
    (o : Site 0 0) (p : G → Amb n) : ℝ :=
  (∑ g ∈ sym, ∏ i, inner ℝ
    (siteTang (locate o) (locate (o + sqMap g (r i).1)) p)
    (siteTang (locate o) (locate (o + sqMap g (r i).2)) p)) / sym.card -
  if k = 1 then (∑ i, dispInner (r i).1 (r i).2) *
    ((∑ i : Fin 2, (‖siteTang (locate o) (locate (o + step 0 0 i)) p‖ ^ 2 +
      ‖siteTang (locate o) (locate (o - step 0 0 i)) p‖ ^ 2)) / 4)
  else 0

omit [Fintype G] in
theorem ambientPoly_eq {k : ℕ} (locate : Site 0 0 → G)
    (sym : Finset (Bool × Bool × Bool)) (r : Fin k → Site 0 0 × Site 0 0)
    (o : Site 0 0) (p : Config G n) :
    ambientPoly locate sym r o (Bg.ambientConfig p) = polyTermOn sym r o (p ∘ locate) := by
  simp [ambientPoly, polyTermOn, unitSquare, tangAt, siteTang, siteSpin, spinCutoff_eq,
    Bg.ambientConfig]

private theorem jet_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} {f g : E → F} {x : E} {a c B : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (h : JetBound r f x a B) (k : JetBound r g x c B) :
    JetBound r (fun y => f y + g y) x (a + c) B := by
  intro j hj
  rw [show (fun y => f y + g y) = f + g from rfl]
  rw [iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  exact (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (h j hj) (k j hj))

private theorem jet_div_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {f : E → ℝ} {x : E} {a B : ℝ}
    (h : JetBound r f x a B) (hf : ContDiff ℝ (⊤ : ℕ∞) f) {c : ℝ} (hc : 0 ≤ c) :
    JetBound r (fun y => f y / c) x (c⁻¹ * a) B := by
  simpa only [div_eq_inv_mul, smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr hc), mul_comm c⁻¹] using
    h.const_smul hf c⁻¹

private theorem inner_siteTang {r : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (hCj : ∀ q : Amb n, JetBound r (spinCutoff n) q C 1)
    (x y z : G) (p : G → Amb n) :
    JetBound r (fun v => inner ℝ (siteTang x y v) (siteTang x z v))
      p ((C + C ^ 3) ^ 2) 6 := by
  have h := (siteTang_jet hC hCj x y p).inner (siteTang_jet hC hCj x z p)
    (siteTang_smooth x y) (siteTang_smooth x z) (by positivity) (by norm_num)
  convert h using 1 <;> norm_num; ring

private theorem polySquare {r : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (hCj : ∀ q : Amb n, JetBound r (spinCutoff n) q C 1)
    (locate : Site 0 0 → G) (o : Site 0 0) (p : G → Amb n) :
    let f := fun v => (∑ i : Fin 2, (‖siteTang (locate o) (locate (o + step 0 0 i)) v‖ ^ 2 +
      ‖siteTang (locate o) (locate (o - step 0 0 i)) v‖ ^ 2)) / 4
    ContDiff ℝ (⊤ : ℕ∞) f ∧ JetBound r f p ((C + C ^ 3) ^ 2) 6 := by
  intro f
  let g := fun i : Fin 2 => fun v : G → Amb n =>
    inner ℝ (siteTang (locate o) (locate (o + step 0 0 i)) v)
      (siteTang (locate o) (locate (o + step 0 0 i)) v)
  let h := fun i : Fin 2 => fun v : G → Amb n =>
    inner ℝ (siteTang (locate o) (locate (o - step 0 0 i)) v)
      (siteTang (locate o) (locate (o - step 0 0 i)) v)
  have hgs (i) : ContDiff ℝ (⊤ : ℕ∞) (g i) :=
    (siteTang_smooth _ _).inner ℝ (siteTang_smooth _ _)
  have hhs (i) : ContDiff ℝ (⊤ : ℕ∞) (h i) :=
    (siteTang_smooth _ _).inner ℝ (siteTang_smooth _ _)
  have hJ (i) : JetBound r (fun v => g i v + h i v) p
      ((C + C ^ 3) ^ 2 + (C + C ^ 3) ^ 2) 6 :=
    jet_add (hgs i) (hhs i) (inner_siteTang hC hCj _ _ _ p) (inner_siteTang hC hCj _ _ _ p)
  have hs := ContDiff.sum (s := (Finset.univ : Finset (Fin 2))) fun i _ => (hgs i).add (hhs i)
  have he : f = fun v => (∑ i, (g i v + h i v)) / 4 := by
    simp only [f, g, h, real_inner_self_eq_norm_sq]
  rw [he]
  refine ⟨hs.div_const _, ?_⟩
  have h := jet_div_const (JetBound.sum (fun i _ => hJ i) (fun i _ => (hgs i).add (hhs i))) hs
    (by norm_num : (0 : ℝ) ≤ 4)
  convert h using 1
  simp
  ring

theorem ambientPoly_jets (n r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [Fintype G] {k : ℕ}, k ≤ 3 →
      ∀ (locate : Site 0 0 → G) (sym : Finset (Bool × Bool × Bool))
        (d : Fin k → Site 0 0 × Site 0 0) (o : Site 0 0),
        let f := ambientPoly (n := n) locate sym d o
        let w := 1 + if k = 1 then |∑ i, dispInner (d i).1 (d i).2| else 0
        ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ p, JetBound r f p (C * w) 18 := by
  obtain ⟨C, hC, hCj⟩ := spinCutoff_jets n r
  let A := (C + C ^ 3) ^ 2
  have hc0 : 0 ≤ C := by linarith
  have hA : 1 ≤ A := by
    dsimp only [A]
    exact one_le_pow₀ (by linarith [pow_nonneg hc0 3])
  refine ⟨8 * A ^ 3 + A, by positivity, ?_⟩
  intro G _ k hk locate sym d o f w
  let g := fun v : G → Amb n =>
    (∑ s ∈ sym, ∏ i : Fin k, inner ℝ
      (siteTang (locate o) (locate (o + sqMap s (d i).1)) v)
      (siteTang (locate o) (locate (o + sqMap s (d i).2)) v)) / sym.card
  let h := fun v : G → Amb n => if k = 1 then (∑ i, dispInner (d i).1 (d i).2) *
    ((∑ i : Fin 2, (‖siteTang (locate o) (locate (o + step 0 0 i)) v‖ ^ 2 +
      ‖siteTang (locate o) (locate (o - step 0 0 i)) v‖ ^ 2)) / 4) else 0
  have hgs' (s : Bool × Bool × Bool) : ContDiff ℝ (⊤ : ℕ∞) (fun v : G → Amb n =>
      ∏ i : Fin k, inner ℝ (siteTang (locate o) (locate (o + sqMap s (d i).1)) v)
        (siteTang (locate o) (locate (o + sqMap s (d i).2)) v)) :=
    contDiff_prod fun _ _ => (siteTang_smooth _ _).inner ℝ (siteTang_smooth _ _)
  have hgs := ContDiff.sum (s := sym) (fun s _ => hgs' s)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hgs.div_const _
  have hgj (p : G → Amb n) : JetBound r g p (8 * A ^ 3) 18 := by
    have hp (s : Bool × Bool × Bool) := jet_product (s := (Finset.univ : Finset (Fin k)))
      (zero_le_one.trans hA) (by norm_num : 0 ≤ (6 : ℝ))
        (fun _ _ => (siteTang_smooth _ _).inner ℝ (siteTang_smooth _ _))
        (fun i _ => inner_siteTang hC hCj (locate o)
          (locate (o + sqMap s (d i).1)) (locate (o + sqMap s (d i).2)) p)
    have hsum := JetBound.sum (s := sym) (fun s _ => hp s) (fun s _ => hgs' s)
    simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul] at hsum
    have hd := jet_div_const hsum hgs (Nat.cast_nonneg sym.card)
    apply jet_dominate hd
    · have hcount : (sym.card : ℝ) ≤ 8 := by
        have hc := Finset.card_le_univ sym
        simp at hc
        exact_mod_cast hc
      have hinv : (sym.card : ℝ)⁻¹ ≤ 1 := by
        rcases Nat.eq_zero_or_pos sym.card with h | hp
        · simp [h]
        · exact inv_le_one_of_one_le₀ (by exact_mod_cast hp)
      have ha : A ^ k ≤ A ^ 3 := pow_le_pow_right₀ hA hk
      exact (mul_le_of_le_one_left (by positivity) hinv).trans (by gcongr)
    · positivity
    · positivity
    · have : (k : ℝ) ≤ 3 := by exact_mod_cast hk
      linarith
  have hsq (p : G → Amb n) := polySquare hC hCj locate o p
  have hh (p : G → Amb n) : ContDiff ℝ (⊤ : ℕ∞) h ∧
      JetBound r h p (A * (if k = 1 then |∑ i, dispInner (d i).1 (d i).2| else 0)) 18 := by
    by_cases hk' : k = 1
    · simp only [h, ite_eq_left hk']
      refine ⟨contDiff_const.mul (hsq p).1, ?_⟩
      have hz := (hsq p).2.const_smul (hsq p).1 (∑ i, dispInner (d i).1 (d i).2)
      have hz' := jet_dominate hz le_rfl (by norm_num) (by positivity) (by norm_num : (6 : ℝ) ≤ 18)
      change JetBound r _ p (A * |∑ i, dispInner (d i).1 (d i).2|) 18
      rw [mul_comm A]
      exact hz'
    · simp only [h, ite_eq_right hk', mul_zero]
      exact ⟨contDiff_const, by simpa using JetBound.const (x := p) 0 18 (by norm_num)⟩
  change ContDiff ℝ (⊤ : ℕ∞) (g - h) ∧ ∀ p, JetBound r (g - h) p ((8 * A ^ 3 + A) * w) 18
  refine ⟨hg.sub (hh 0).1, fun p => ?_⟩
  apply jet_dominate (jet_sub hg (hh p).1 (hgj p) (hh p).2) _ (by norm_num) _ le_rfl
  · dsimp [w]
    split <;> nlinarith [show 0 ≤ 8 * A ^ 3 * |∑ i, dispInner (d i).1 (d i).2| by positivity]
  · dsimp [w]
    split <;> positivity

end SigmaModel.LocNear
