module

public import SigmaModel.Proofs.Tools.AngleGrowth.Growth
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Vector
public import SigmaModel.Statements.Lift.GaussianBounds

/-!
# Uniform growth calculus for LiftInverseVectorError
L3965–L3981. Bounds with arbitrarily small losses in exponential rate absorb
fixed powers of the logarithmic scale. All estimates are uniform over the
Gaussian data and the coordinate count.
-/

@[expose] public section

open Filter Set Finset
open scoped Matrix
namespace SigmaModel.LiftInverseVectorError

open Bg Bg.Homotopy LiftFlatScore Tools

noncomputable section

/-- Uniform angle data over a family of finite coordinate spaces. -/
structure GaussianContext where
  X : Type 1
  I : X → Type
  finite : ∀ x, Fintype (I x)
  dec : ∀ x, DecidableEq (I x)
  s : X → ℝ
  P : (x : X) → Matrix (I x) (I x) ℝ
  m : (x : X) → I x → ℝ
  C : ℝ
  B : ℝ
  D : ℕ
  hC : 0 < C
  hB : 0 < B
  hs : ∀ x, 1 ≤ s x
  hP : ∀ x, (P x).PosDef
  hdiag : ∀ x i, P x i i ≤ C
  hcard : ∀ x, (@Fintype.card (I x) (finite x) : ℝ) ≤ B * s x ^ D
  hm : ∀ x, letI := finite x; ‖m x‖ ≤ B * s x ^ (45 : ℕ)

namespace GaussianContext

variable {G : GaussianContext}
local instance (x : G.X) : Fintype (G.I x) := G.finite x
local instance (x : G.X) : DecidableEq (G.I x) := G.dec x

abbrev eventually (G : GaussianContext) := Filter.comap G.s atTop

abbrev Family (G : GaussianContext) (L : G.X → Type) :=
  (x : G.X) → (G.I x → ℝ) → L x → ℝ

abbrev Scalar (G : GaussianContext) := G.Family (fun _ => Unit)
abbrev Vector (G : GaussianContext) := G.Family G.I
abbrev Two (G : GaussianContext) := G.Family (fun x => G.I x × G.I x)

/-- Uniform exponential rate with a polynomial envelope in the arguments. -/
structure Growth {L : G.X → Type} (f : G.Family L) (p : ℝ) : Prop where
  jets : ∀ x j, HasPolynomialJets (fun z => f x z j)
  bound : ∃ a : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x in G.eventually, ∀ z j, |f x z j| ≤
      Real.exp ((p + ε) * G.s x) * (1 + ‖z‖) ^ a

/-- Uniform exponential rate on a moving coordinate box. -/
def Window {L : G.X → Type} (f : G.Family L) (u p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in G.eventually,
    ∀ z, ‖z‖ ≤ G.s x ^ u → ∀ j, |f x z j| ≤ Real.exp ((p + ε) * G.s x)

theorem eventually_scale_ge (G : GaussianContext) (a : ℝ) :
    ∀ᶠ x in G.eventually, a ≤ G.s x :=
  Filter.eventually_comap.mpr ((eventually_ge_atTop a).mono fun _ hs _ hx => hx ▸ hs)

theorem polynomial_absorb (G : GaussianContext) (K : ℝ) (e : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in G.eventually, K * G.s x ^ e ≤ Real.exp (ε * G.s x) := by
  have he := Real.tendsto_exp_atTop.eventually_ge_atTop
    (max 0 K * e.factorial / (ε / 2) ^ e)
  obtain ⟨t, ht⟩ := eventually_atTop.mp he
  filter_upwards [G.eventually_scale_ge (t / (ε / 2))] with x hx
  have hhalf : 0 < ε / 2 := by positivity
  have h1 := ht _ ((div_le_iff₀ hhalf).mp hx |>.trans_eq (mul_comm _ _))
  have h2 := Real.pow_div_factorial_le_exp ((ε / 2) * G.s x)
    (by positivity [G.hs x]) e
  rw [mul_pow] at h2
  have h3 : G.s x ^ e ≤ Real.exp ((ε / 2) * G.s x) * e.factorial / (ε / 2) ^ e := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hfac : 0 < (e.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos e
    nlinarith [(div_le_iff₀ hfac).mp h2]
  calc
    _ ≤ max 0 K * G.s x ^ e :=
      mul_le_mul_of_nonneg_right (le_max_right 0 K) (by positivity [G.hs x])
    _ ≤ max 0 K * (Real.exp ((ε / 2) * G.s x) * e.factorial / (ε / 2) ^ e) := by gcongr
    _ = (max 0 K * e.factorial / (ε / 2) ^ e) * Real.exp ((ε / 2) * G.s x) := by ring
    _ ≤ Real.exp ((ε / 2) * G.s x) * Real.exp ((ε / 2) * G.s x) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

variable {L Q : G.X → Type} {f g : G.Family L} {p q u : ℝ}

theorem Growth.of_bound (hjets : ∀ x j, HasPolynomialJets (fun z => f x z j))
    (K : ℝ) (e a : ℕ) (h : ∀ᶠ x in G.eventually, ∀ z j,
      |f x z j| ≤ K * G.s x ^ e * Real.exp (p * G.s x) * (1 + ‖z‖) ^ a) :
    Growth f p := by
  refine ⟨hjets, a, fun ε hε => ?_⟩
  filter_upwards [h, G.polynomial_absorb K e hε] with x hx hk z j
  refine (hx z j).trans ?_
  calc
    _ ≤ Real.exp (ε * G.s x) * Real.exp (p * G.s x) * (1 + ‖z‖) ^ a := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem Growth.mono (h : Growth f p) (hpq : p ≤ q) : Growth f q := by
  obtain ⟨a, ha⟩ := h.bound
  refine ⟨h.jets, a, fun ε hε => ?_⟩
  filter_upwards [ha ε hε] with x hx z j
  exact (hx z j).trans (by gcongr; exact G.hs x |>.trans' zero_le_one)

theorem Growth.reindex (h : Growth f p) (k : (x : G.X) → Q x → L x) :
    Growth (fun x z j => f x z (k x j)) p := by
  obtain ⟨a, ha⟩ := h.bound
  exact ⟨fun x j => h.jets x _, a, fun ε hε =>
    (ha ε hε).mono fun x hx z j => hx z (k x j)⟩

theorem Growth.neg (h : Growth f p) : Growth (fun x z j => -f x z j) p := by
  obtain ⟨a, ha⟩ := h.bound
  refine ⟨fun x j => ?_, a, fun ε hε => (ha ε hε).mono fun x hx z j => ?_⟩
  · convert jets_sub (jets_const 0) (h.jets x j) using 1
    ext z
    simp
  · simpa using hx z j

theorem Growth.mul (hf : Growth f p) (hg : Growth g q) :
    Growth (fun x z j => f x z j * g x z j) (p + q) := by
  obtain ⟨a, ha⟩ := hf.bound
  obtain ⟨b, hb⟩ := hg.bound
  refine ⟨fun x j => jets_mul (hf.jets x j) (hg.jets x j), a + b, fun ε hε => ?_⟩
  filter_upwards [ha (ε / 2) (by positivity), hb (ε / 2) (by positivity)] with x hx hy z j
  rw [abs_mul, pow_add]
  calc
    _ ≤ (Real.exp ((p + ε / 2) * G.s x) * (1 + ‖z‖) ^ a) *
        (Real.exp ((q + ε / 2) * G.s x) * (1 + ‖z‖) ^ b) :=
      mul_le_mul (hx z j) (hy z j) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [show (p+q+ε)*G.s x = (p+ε/2)*G.s x + (q+ε/2)*G.s x by ring,
        Real.exp_add]
      ring

theorem Growth.add (hf : Growth f p) (hg : Growth g p) :
    Growth (fun x z j => f x z j + g x z j) p := by
  obtain ⟨a, ha⟩ := hf.bound
  obtain ⟨b, hb⟩ := hg.bound
  refine ⟨fun x j => jets_add (hf.jets x j) (hg.jets x j), max a b, fun ε hε => ?_⟩
  filter_upwards [ha (ε/2) (by positivity), hb (ε/2) (by positivity),
    G.polynomial_absorb 2 0 (show 0 < ε/2 by positivity)] with x hx hy hk z j
  have hz : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h1 := (hx z j).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (le_max_left a b)) (Real.exp_pos _).le)
  have h2 := (hy z j).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (le_max_right a b)) (Real.exp_pos _).le)
  have hk' : 2 ≤ Real.exp ((ε/2) * G.s x) := by simpa using hk
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * Real.exp ((p+ε/2)*G.s x) * (1+‖z‖) ^ max a b := by linarith
    _ ≤ Real.exp ((ε/2)*G.s x) * Real.exp ((p+ε/2)*G.s x) *
        (1+‖z‖) ^ max a b := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem Growth.zero (p : ℝ) : Growth (G := G) (L := L) (fun _ _ _ => 0) p :=
  ⟨fun _ _ => jets_const 0, 0, fun _ _ => Filter.Eventually.of_forall
    fun _ _ _ => by simp [Real.exp_nonneg]⟩

theorem Growth.sum_finset {α : Type} (S : Finset α) (f : α → G.Family L)
    (h : ∀ i ∈ S, Growth (f i) p) : Growth (fun x z j => ∑ i ∈ S, f i x z j) p := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Growth.zero (G := G) (L := L) p)
  | insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self i S)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Growth.sum_coord {f : G.Family (fun x => G.I x × L x)} (h : Growth f p) :
    Growth (L := L) (fun x z j => ∑ i, f x z (i, j)) p := by
  obtain ⟨a, ha⟩ := h.bound
  refine ⟨fun x j => ?_, a, fun ε hε => ?_⟩
  · have he : (fun z => ∑ i : G.I x, f x z (i,j)) =
        ∑ i : G.I x, (fun z => f x z (i,j)) := by
      funext z
      rw [Finset.sum_apply]
    rw [he]
    exact jets_sum univ (fun i _ => h.jets x (i,j))
  · filter_upwards [ha (ε/2) (by positivity),
      G.polynomial_absorb G.B G.D (show 0 < ε/2 by positivity)] with x hx hk z j
    calc
      _ ≤ ∑ i, |f x z (i, j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : G.I x, Real.exp ((p+ε/2)*G.s x) * (1+‖z‖)^a :=
        Finset.sum_le_sum fun i _ => hx z (i, j)
      _ = (Fintype.card (G.I x) : ℝ) * Real.exp ((p+ε/2)*G.s x) * (1+‖z‖)^a := by
        simp [mul_assoc]
      _ ≤ Real.exp ((ε/2)*G.s x) * Real.exp ((p+ε/2)*G.s x) * (1+‖z‖)^a := by
        gcongr
        exact (G.hcard x).trans hk
      _ = _ := by rw [← Real.exp_add]; congr 2; ring

end GaussianContext
end
end SigmaModel.LiftInverseVectorError
