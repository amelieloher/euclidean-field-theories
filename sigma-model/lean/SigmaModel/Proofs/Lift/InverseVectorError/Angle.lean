module

public import SigmaModel.Proofs.Lift.InverseVectorError.Growth

/-!
# Angle operators on uniform families
L3965–L3981, for LiftInverseVectorError. Transfer global and window bounds
through the scalar and vector Gaussian homotopies.
-/

@[expose] public section

open Filter Finset Set
namespace SigmaModel.LiftInverseVectorError.GaussianContext

open Bg Bg.Homotopy LiftFlatScore Tools

noncomputable section

variable {G : GaussianContext}
local instance (x : G.X) : Fintype (G.I x) := G.finite x
local instance (x : G.X) : DecidableEq (G.I x) := G.dec x
variable {L : G.X → Type} {f : G.Family L} {p q u v : ℝ}

def angle0 (f : G.Family L) : G.Family (fun x => G.I x × L x) :=
  fun x z j => gaussianG0 (G.P x) (G.m x) (fun y => f x y j.2) z j.1

def angle1 (f : G.Vector) : G.Two :=
  fun x z j => gaussianG1 (G.P x) (G.m x) (f x) z j.1 j.2

private theorem jet_zero {x : G.X} {f : (G.I x → ℝ) → ℝ}
    (hf : HasPolynomialJets f) {z : G.I x → ℝ} {K : ℝ} (h : |f z| ≤ K) :
    JetAt 0 f z K :=
  ⟨(hf.1.of_le (by simp)).contDiffAt, fun k hk => by
    have : k = 0 := by omega
    subst k
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h⟩

private theorem jet_value {x : G.X} {f : (G.I x → ℝ) → ℝ}
    {z : G.I x → ℝ} {K : ℝ} (h : JetAt 0 f z K) : |f z| ≤ K := by
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h.norm_le 0 le_rfl

theorem Growth.angle0 (hf : Growth f p) : Growth (angle0 f) p := by
  obtain ⟨a, ha⟩ := hf.bound
  obtain ⟨K, hK, hg⟩ := gaussianG0_growth G.C G.B G.D 45 0 a G.hC.le G.hB.le
  refine ⟨fun x j => jets_gaussianG0 (G.P x) (G.m x) (hf.jets x j.2) j.1,
    a, fun ε hε => ?_⟩
  filter_upwards [ha (ε/2) (by positivity),
    G.polynomial_absorb K (45*a + G.D*(a+1)) (show 0 < ε/2 by positivity)] with x hx hk z j
  have hb := jet_value (G := G) (x := x)
    (hg (G.s x) (Real.exp ((p+ε/2)*G.s x)) (G.P x) (G.m x)
    (fun y => f x y j.2) (G.hs x) (Real.exp_pos _).le (G.hP x).posSemidef
    (G.hdiag x) (G.hcard x) (G.hm x)
    (fun y => jet_zero (G := G) (x := x) (hf.jets x j.2) (hx y j.2))
    j.1 z)
  refine hb.trans ?_
  calc
    _ = (K * G.s x ^ (45*a + G.D*(a+1))) * Real.exp ((p+ε/2)*G.s x) *
        (1+‖z‖)^a := by ring
    _ ≤ Real.exp ((ε/2)*G.s x) * Real.exp ((p+ε/2)*G.s x) * (1+‖z‖)^a := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem Growth.angle1 {f : G.Vector} (hf : Growth f p) : Growth (angle1 f) p := by
  obtain ⟨a, ha⟩ := hf.bound
  obtain ⟨K, hK, hg⟩ := gaussianG1_growth G.C G.B G.D 45 0 a G.hC.le G.hB.le
  refine ⟨fun x j => (GaussianHomotopyVector.proof (G.P x) (G.m x) (f x)
    (G.hP x) (hf.jets x)).2.1 j.1 j.2, a, fun ε hε => ?_⟩
  filter_upwards [ha (ε/2) (by positivity),
    G.polynomial_absorb K (45*a + G.D*(a+1)) (show 0 < ε/2 by positivity)] with x hx hk z j
  have hb := jet_value (G := G) (x := x)
    (hg (G.s x) (Real.exp ((p+ε/2)*G.s x)) (G.P x) (G.m x)
    (f x) (G.hs x) (Real.exp_pos _).le (G.hP x).posSemidef
    (G.hdiag x) (G.hcard x) (G.hm x) (fun i y => jet_zero (G := G) (x := x) (hf.jets x i) (hx y i))
    j.1 j.2 z)
  refine hb.trans ?_
  calc
    _ = (K * G.s x ^ (45*a + G.D*(a+1))) * Real.exp ((p+ε/2)*G.s x) *
        (1+‖z‖)^a := by ring
    _ ≤ Real.exp ((ε/2)*G.s x) * Real.exp ((p+ε/2)*G.s x) * (1+‖z‖)^a := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem Growth.window (hf : Growth f p) (u : ℝ) : Window f u p := by
  obtain ⟨a, ha⟩ := hf.bound
  obtain ⟨N, hN⟩ := exists_nat_ge u
  intro ε hε
  filter_upwards [ha (ε/2) (by positivity),
    G.polynomial_absorb (2^a) (N*a) (show 0 < ε/2 by positivity)] with x hx hk z hz j
  have hs := G.hs x
  have h1 : 1 + ‖z‖ ≤ 2 * G.s x ^ N := by
    have h2 := (Real.rpow_le_rpow_of_exponent_le hs hN)
    rw [Real.rpow_natCast] at h2
    linarith [hz.trans h2, one_le_pow₀ hs (n := N)]
  calc
    _ ≤ _ := hx z j
    _ ≤ Real.exp ((p+ε/2)*G.s x) * (2*G.s x^N)^a := by gcongr
    _ = Real.exp ((p+ε/2)*G.s x) * (2^a * G.s x^(N*a)) := by
      rw [mul_pow, pow_mul]
    _ ≤ Real.exp ((p+ε/2)*G.s x) * Real.exp ((ε/2)*G.s x) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem Window.reindex {Q : G.X → Type} (h : Window f u p)
    (k : (x : G.X) → Q x → L x) : Window (fun x z j => f x z (k x j)) u p :=
  fun ε hε => (h ε hε).mono fun x hx z hz j => hx z hz (k x j)

theorem Window.neg (h : Window f u p) : Window (fun x z j => -f x z j) u p :=
  fun ε hε => (h ε hε).mono fun x hx z hz j => by simpa using hx z hz j

theorem Window.mul {g : G.Family L} (hf : Window f u p) (hg : Window g u q) :
    Window (fun x z j => f x z j * g x z j) u (p+q) := by
  intro ε hε
  filter_upwards [hf (ε/2) (by positivity), hg (ε/2) (by positivity)] with x hx hy z hz j
  rw [abs_mul]
  calc
    _ ≤ Real.exp ((p+ε/2)*G.s x) * Real.exp ((q+ε/2)*G.s x) :=
      mul_le_mul (hx z hz j) (hy z hz j) (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem Window.sum_coord {f : G.Family (fun x => G.I x × L x)} (h : Window f u p) :
    Window (L := L) (fun x z j => ∑ i, f x z (i,j)) u p := by
  intro ε hε
  filter_upwards [h (ε/2) (by positivity),
    G.polynomial_absorb G.B G.D (show 0 < ε/2 by positivity)] with x hx hk z hz j
  calc
    _ ≤ ∑ i, |f x z (i,j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : G.I x, Real.exp ((p+ε/2)*G.s x) :=
      Finset.sum_le_sum fun i _ => hx z hz (i,j)
    _ = (Fintype.card (G.I x) : ℝ) * Real.exp ((p+ε/2)*G.s x) := by simp
    _ ≤ Real.exp ((ε/2)*G.s x) * Real.exp ((p+ε/2)*G.s x) :=
      mul_le_mul_of_nonneg_right ((G.hcard x).trans hk) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem Window.add {g : G.Family L} (hf : Window f u p) (hg : Window g u p) :
    Window (fun x z j => f x z j + g x z j) u p := by
  intro ε hε
  filter_upwards [hf (ε/2) (by positivity), hg (ε/2) (by positivity),
    G.polynomial_absorb 2 0 (show 0 < ε/2 by positivity)] with x hx hy hk z hz j
  have hk' : 2 ≤ Real.exp ((ε/2)*G.s x) := by simpa using hk
  calc
    _ ≤ |f x z j| + |g x z j| := abs_add_le _ _
    _ ≤ 2 * Real.exp ((p+ε/2)*G.s x) := by linarith [hx z hz j, hy z hz j]
    _ ≤ Real.exp ((ε/2)*G.s x) * Real.exp ((p+ε/2)*G.s x) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem Window.sum_finset {α : Type} (S : Finset α) (f : α → G.Family L)
    (h : ∀ i ∈ S, Window (f i) u p) : Window (fun x z j => ∑ i ∈ S, f i x z j) u p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (Growth.zero (G := G) (L := L) p).window u
  | insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self i S)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Window.angle0 (hwin : LiftGaussianWindow.Stmt) (hf : Growth f p)
    (h : Window f v q) (hu : 45 < u) (huv : u < v) : Window (angle0 f) u q := by
  obtain ⟨a, ha⟩ := hf.bound
  obtain ⟨A, hA⟩ := exists_nat_ge (p+1)
  let B := max 1 G.B
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨K, δ, hK, hδ, s₀, hs₀, H⟩ := hwin G.C B G.D A a 0 u v G.hC hB hu huv
  intro ε hε
  filter_upwards [ha 1 zero_lt_one, h (ε/2) (by positivity), G.eventually_scale_ge s₀,
    G.polynomial_absorb (2*K) 0 (show 0 < ε/2 by positivity),
    G.eventually_scale_ge (max 1 (-(q+ε/2)/δ))] with x hx hy hs hk ht z hz j
  have hglobal (k : ℕ) (hk : k ≤ 0) (z : G.I x → ℝ) :
      ‖iteratedFDeriv ℝ k (fun y => f x y j.2) z‖ ≤
        B * Real.exp (A * G.s x) * (1+‖z‖)^a := by
    have : k = 0 := by omega
    subst k
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    refine (hx z j.2).trans ?_
    have hB1 : 1 ≤ B := le_max_left _ _
    calc
      _ ≤ Real.exp (A*G.s x) * (1+‖z‖)^a := by gcongr; linarith [G.hs x]
      _ ≤ _ := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) hB1
  have hlocal : LiftJetLe 0 {z | ‖z‖ ≤ G.s x ^ v} (Real.exp ((q+ε/2)*G.s x))
      (fun y => f x y j.2) :=
    ⟨(hf.jets x j.2).1.contDiffOn.of_le (by simp), fun k hk z hz => by
      have : k = 0 := by omega
      subst k
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hy z hz j.2⟩
  have hc := (H (G.s x) (Real.exp ((q+ε/2)*G.s x)) (G.P x) (G.m x)
    (fun y => f x y j.2) hs (Real.exp_pos _).le (G.hP x) (G.hdiag x)
    ((G.hcard x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity [G.hs x])))
    ((G.hm x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity [G.hs x])))
    (hf.jets x j.2) hglobal hlocal j.1).2 0 le_rfl z hz
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hc
  have htail : -δ * G.s x ^ 2 ≤ (q+ε/2)*G.s x := by
    have h := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans ht)
    nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ G.s x by linarith [G.hs x])]
  have hk' : 2*K ≤ Real.exp ((ε/2)*G.s x) := by simpa using hk
  refine hc.trans ?_
  calc
    _ ≤ K * Real.exp ((q+ε/2)*G.s x) + K * Real.exp ((q+ε/2)*G.s x) := by gcongr
    _ = (2*K) * Real.exp ((q+ε/2)*G.s x) := by ring
    _ ≤ Real.exp ((ε/2)*G.s x) * Real.exp ((q+ε/2)*G.s x) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end
end SigmaModel.LiftInverseVectorError.GaussianContext
