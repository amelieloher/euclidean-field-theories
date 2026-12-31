module

public import SigmaModel.Proofs.Gap.NormalizeThree.Window

/-!
# `GapNormalizeThree`

Normalize the projection, removal and insertion costs at P2:L6271–6279
and both branches of the disk bound at P2:L6308–6312.
-/

public section

namespace SigmaModel.GapNormalizeThree

private theorem normalize_projection
    {B M C η c x g g' P P' R Q U : ℝ}
    (hB : 1 ≤ B) (hM : 1 ≤ M) (hC : B*B*M ≤ C)
    (hg : 0 < g) (hg' : 0 < g') (hratio : g/g' ≤ M)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hremoval : R ≤ B*Q)
    (hprojection : P' ≤ g'/g*P + B*Real.exp (-c*x)*R)
    (hU : U = P+Real.exp (-c*x)*R) :
    P'/g' ≤ P/g+C*Real.exp (-(c-3*η)*x)*(Real.exp (-3*η*x)*Q/g) ∧
    U/g ≤ P/g+C*Real.exp (-(c-3*η)*x)*(Real.exp (-3*η*x)*Q/g) := by
  let err := Real.exp (-(c-3*η)*x)*(Real.exp (-3*η*x)*Q/g)
  have herr : 0 ≤ err := by dsimp [err]; positivity
  have hexp : Real.exp (-(c-3*η)*x)*Real.exp (-3*η*x) = Real.exp (-c*x) := by
    rw [← Real.exp_add, show -(c-3*η)*x + -3*η*x = -c*x by ring]
  have herr_eq : err = Real.exp (-c*x)*Q/g := by
    dsimp [err]
    rw [← mul_div_assoc, ← mul_assoc, hexp]
  have hrem : Real.exp (-c*x)*R/g ≤ B*err := calc
    _ ≤ Real.exp (-c*x)*(B*Q)/g := by gcongr
    _ = _ := by rw [herr_eq]; ring
  have hnon : 0 ≤ Real.exp (-c*x)*R/g := by positivity
  have hBpos : 0 ≤ B := zero_le_one.trans hB
  have hMpos : 0 ≤ M := zero_le_one.trans hM
  have hBM : B ≤ B*B*M := calc
    B ≤ B*B := by simpa using mul_le_mul_of_nonneg_left hB hBpos
    _ ≤ B*B*M := by simpa using mul_le_mul_of_nonneg_left hM (mul_nonneg hBpos hBpos)
  constructor
  · calc
      P'/g' ≤ (g'/g*P+B*Real.exp (-c*x)*R)/g' := by gcongr
      _ = P/g+B*(g/g')*(Real.exp (-c*x)*R/g) := by field_simp
      _ ≤ P/g+B*M*(B*err) := by
        exact add_le_add le_rfl
          (mul_le_mul (mul_le_mul_of_nonneg_left hratio hBpos) hrem hnon
            (mul_nonneg hBpos hMpos))
      _ = P/g+(B*B*M)*err := by ring
      _ ≤ P/g+C*err := by gcongr
      _ = _ := by dsimp [err]; ring
  · rw [hU, add_div]
    calc
      _ ≤ P/g+B*err := add_le_add le_rfl hrem
      _ ≤ P/g+C*err := by gcongr; exact hBM.trans hC
      _ = _ := by dsimp [err]; ring

private theorem normalize_insertion
    {B M C s η T m x x' g g' I I' U : ℝ}
    (hB : 0 ≤ B) (hC : B*(M*Real.exp T) ≤ C) (hηx : 0 ≤ η*x)
    (hg : 0 < g) (hg' : 0 < g') (hratio : g/g' ≤ M)
    (hdelta : s*(x-x') ≤ T) (hU : 0 ≤ U)
    (hinsertion : I' ≤ m*I+B*Real.exp ((s-η)*x)*U) :
    Real.exp (-s*x')*I'/g' ≤
      (m*Real.exp (s*(x-x'))*g/g')*(Real.exp (-s*x)*I/g)+C*(U/g) := by
  have hcarry : Real.exp (s*(x-x'))*Real.exp (-s*x) = Real.exp (-s*x') := by
    rw [← Real.exp_add, show s*(x-x') + -s*x = -s*x' by ring]
  have hexp : Real.exp (-s*x')*Real.exp ((s-η)*x) ≤ Real.exp T := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _ = s*(x-x') - η*x := by ring
      _ ≤ s*(x-x') := sub_le_self _ hηx
      _ ≤ T := hdelta
  have hcoef : B*(g/g'*(Real.exp (-s*x')*Real.exp ((s-η)*x))) ≤ C := by
    apply le_trans _ hC
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hratio hexp (by positivity) ((div_nonneg hg.le hg'.le).trans hratio)) hB
  calc
    _ ≤ Real.exp (-s*x')*(m*I+B*Real.exp ((s-η)*x)*U)/g' := by gcongr
    _ = (m*Real.exp (s*(x-x'))*g/g')*(Real.exp (-s*x)*I/g) +
          B*(g/g'*(Real.exp (-s*x')*Real.exp ((s-η)*x)))*(U/g) := by
      have heq :
          (m*Real.exp (s*(x-x'))*g/g')*(Real.exp (-s*x)*I/g) =
          (Real.exp (s*(x-x'))*Real.exp (-s*x))*(m*I)/g' := by
        field_simp
      rw [heq, hcarry]
      field_simp
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef (by positivity))

private theorem normalize_disk
    {B M T η E Q : ℝ} {k i : ℕ} {b G P I U : ℕ → ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hT : 0 ≤ T) (hη : 0 ≤ η) (hE : 0 ≤ E)
    (hb : 0 ≤ b i) (hG : ∀ l ≤ i, 0 < G l) (hG0 : G 0 = 1)
    (hwindow : ∀ l, i-k ≤ l → l ≤ i → 2*η*(b l-b i) ≤ T ∧ G l/G i ≤ M)
    (hP : 0 ≤ P (i-k)) (hI : 0 ≤ I (i-k))
    (hU : ∀ l ∈ Finset.Ico (i-k) i, 0 ≤ U l)
    (hdisk : Q ≤ B*Real.exp (η*b i)*
      ((∑ l ∈ Finset.Ico (i-k) i, U l) + if i < k then E else
        P (i-k)+Real.exp (-4*Real.pi*b (i-k))*I (i-k))) :
    Real.exp (-3*η*b i)*Q/G i ≤ B*(M*Real.exp T)*
      (E+P (i-k)/G (i-k)+Real.exp (-(4*Real.pi+2*η)*b (i-k))*I (i-k)/G (i-k)+
        ∑ l ∈ Finset.Ico (i-k) i, U l/G l) := by
  let w := Real.exp (-2*η*b i)/G i
  let K := M*Real.exp T
  let p := P (i-k)/G (i-k)
  let j := Real.exp (-(4*Real.pi+2*η)*b (i-k))*I (i-k)/G (i-k)
  let fallback := if i < k then E else P (i-k)+Real.exp (-4*Real.pi*b (i-k))*I (i-k)
  have hGi := hG i le_rfl
  have hGl := hG (i-k) (Nat.sub_le i k)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hj : 0 ≤ j := by dsimp [j]; positivity
  have hweight {l : ℕ} (hlo : i-k ≤ l) (hli : l ≤ i) {t : ℝ} (ht : t ≤ T) :
      Real.exp t*(G l/G i) ≤ K := by
    calc
      _ ≤ Real.exp T*M :=
        mul_le_mul (Real.exp_le_exp.mpr ht) (hwindow l hlo hli).2
          (div_nonneg (hG l hli).le hGi.le)
          (Real.exp_pos _).le
      _ = K := mul_comm _ _
  have hplain {l : ℕ} (hlo : i-k ≤ l) (hli : l ≤ i) {x : ℝ} (hx : 0 ≤ x) :
      w*x ≤ K*(x/G l) := by
    have hGl := hG l hli
    have ht : -2*η*b i ≤ T := (by
      have hηb := mul_nonneg hη hb
      linarith only [hηb] : -2*η*b i ≤ 0).trans hT
    calc
      _ = (Real.exp (-2*η*b i)*(G l/G i))*(x/G l) := by dsimp [w]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hweight hlo hli ht) (div_nonneg hx hGl.le)
  have hsum : w*(∑ l ∈ Finset.Ico (i-k) i, U l) ≤
      K*(∑ l ∈ Finset.Ico (i-k) i, U l/G l) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun l hl =>
      hplain (Finset.mem_Ico.mp hl).1 (Finset.mem_Ico.mp hl).2.le (hU l hl)
  have hfallback : w*fallback ≤ K*(E+p+j) := by
    by_cases hik : i < k
    · have hzero := Nat.sub_eq_zero_of_le hik.le
      dsimp [fallback]
      rw [ite_eq_left hik]
      calc
        _ ≤ K*(E/G 0) := hplain (by rw [hzero]) (Nat.zero_le i) hE
        _ ≤ _ := by
          rw [hG0, div_one]
          exact mul_le_mul_of_nonneg_left (by linarith only [hp, hj]) hK
    · have hd := (hwindow (i-k) le_rfl (Nat.sub_le i k)).1
      have hexp :
          Real.exp (2*η*(b (i-k)-b i))*Real.exp (-(4*Real.pi+2*η)*b (i-k)) =
            Real.exp (-2*η*b i)*Real.exp (-4*Real.pi*b (i-k)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hins : w*(Real.exp (-4*Real.pi*b (i-k))*I (i-k)) ≤ K*j := calc
        _ = (Real.exp (-2*η*b i)*Real.exp (-4*Real.pi*b (i-k)))*I (i-k)/G i := by
          dsimp [w]
          ring
        _ = (Real.exp (2*η*(b (i-k)-b i))*(G (i-k)/G i))*j := by
          rw [← hexp]
          dsimp [j]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (hweight le_rfl (Nat.sub_le i k) hd) hj
      dsimp [fallback]
      rw [ite_eq_right hik, mul_add]
      calc
        _ ≤ K*p+K*j := add_le_add (hplain le_rfl (Nat.sub_le i k) hP) hins
        _ ≤ _ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (by linarith only [hE]) hK
  calc
    _ ≤ Real.exp (-3*η*b i)*
        (B*Real.exp (η*b i)*((∑ l ∈ Finset.Ico (i-k) i, U l)+fallback))/G i := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdisk (Real.exp_pos _).le) hGi.le
    _ = B*((Real.exp (-3*η*b i)*Real.exp (η*b i))/G i*
        ((∑ l ∈ Finset.Ico (i-k) i, U l)+fallback)) := by ring
    _ = B*(w*(∑ l ∈ Finset.Ico (i-k) i, U l)+w*fallback) := by
      rw [← Real.exp_add, show -3*η*b i + η*b i = -2*η*b i by ring, ← mul_add]
    _ ≤ B*(K*(∑ l ∈ Finset.Ico (i-k) i, U l/G l)+K*(E+p+j)) :=
      mul_le_mul_of_nonneg_left (add_le_add hsum hfallback) hB
    _ = _ := by dsimp [K, p, j]; ring

theorem proof : GapNormalizeThree.Stmt := by
  intro L hL B D η c hB hD hη _ k hk
  let s := 4*Real.pi+2*η
  let M := B*(1+(k:ℝ)*D)
  let T := s*((k:ℝ)*D)
  let C := max (B*B*M) (B*(M*Real.exp T))
  have hBpos : 0 ≤ B := zero_le_one.trans hB
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hkD : 0 ≤ (k:ℝ)*D := by positivity
  have hT : 0 ≤ T := mul_nonneg hs hkD
  have hM : 1 ≤ M := by
    dsimp [M]
    simpa using mul_le_mul hB (show 1 ≤ 1+(k:ℝ)*D by linarith only [hkD])
      zero_le_one hBpos
  have hCproj : B*B*M ≤ C := le_max_left _ _
  have hCins : B*(M*Real.exp T) ≤ C := le_max_right _ _
  have hBC : B ≤ C := calc
    B ≤ B*B := by simpa using mul_le_mul_of_nonneg_left hB hBpos
    _ ≤ B*B*M := by simpa using mul_le_mul_of_nonneg_left hM (mul_nonneg hBpos hBpos)
    _ ≤ C := hCproj
  refine ⟨C, hB.trans hBC, ?_⟩
  intro H hH β hβ J b G hscale hinc E hE P R Q I U hnon hR hP₀ hI₀ hproj hrem hu hins hdisk
  have hG (i : ℕ) (hi : i ≤ J) : 0 < G i := (hscale.2.2.2.2.1 i hi).2.1
  have hb (i : ℕ) (hi : i ≤ J) : 0 ≤ b i :=
    zero_le_one.trans (hH.trans (hscale.2.2.2.2.1 i hi).1)
  have hG₀ := hscale.2.2.1
  have hwindow {l i : ℕ} (hli : l ≤ i) (hi : i ≤ J) (hki : i-l ≤ k) :
      |b l - b i| ≤ (k:ℝ)*D ∧ G l/G i ≤ M :=
    window_bounds (by omega) (zero_lt_one.trans_le hB) hH hD hscale hinc hli hi hki
  have hstep {i : ℕ} (hi : i < J) :
      |b i - b (i+1)| ≤ (k:ℝ)*D ∧ G i/G (i+1) ≤ M :=
    hwindow (Nat.le_succ i) (Nat.succ_le_of_lt hi) (by omega)
  have hU (i : ℕ) (hi : i < J) : 0 ≤ U i := by
    rw [hu i hi]
    exact add_nonneg (hnon i hi.le).1 (mul_nonneg (Real.exp_pos _).le (hR i hi))
  have hproj' (i : ℕ) (hi : i < J) :=
    normalize_projection (η := η) hB hM hCproj (hG i hi.le) (hG (i+1) (by omega))
      (hstep hi).2 (hR i hi) (hnon i hi.le).2.1 (hrem i hi) (hproj i hi) (hu i hi)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, fun i hi => (hproj' i hi).1, fun i hi => (hproj' i hi).2, ?_, ?_⟩
  · intro i hi
    obtain ⟨hP, hQ, hI⟩ := hnon i hi
    have hGi := hG i hi
    exact ⟨by positivity, by positivity, by positivity⟩
  · intro i hi
    have hGi := hG i hi.le
    have hGi' := hG (i+1) (Nat.succ_le_of_lt hi)
    exact ⟨div_nonneg (hU i hi) hGi.le, by unfold gapInsertionFactor; positivity⟩
  · simpa only [hG₀, div_one] using hP₀.trans (mul_le_mul_of_nonneg_right hBC hE)
  · rw [hG₀, div_one, hscale.2.1]
    have hβpos : 0 ≤ β := zero_le_one.trans (hH.trans hβ)
    calc
      _ ≤ Real.exp (-(4*Real.pi+2*η)*β)*(B*Real.exp ((4*Real.pi+η)*β)*E) :=
        mul_le_mul_of_nonneg_left hI₀ (Real.exp_pos _).le
      _ = B*(Real.exp (-(4*Real.pi+2*η)*β)*Real.exp ((4*Real.pi+η)*β))*E := by ring
      _ = B*Real.exp (-η*β)*E := by
        rw [← Real.exp_add, show -(4*Real.pi+2*η)*β + (4*Real.pi+η)*β = -η*β by ring]
      _ ≤ C*E := by
        have hexp : Real.exp (-η*β) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith only [mul_nonneg hη.le hβpos])
        have hcoef : B*Real.exp (-η*β) ≤ B := by
          simpa using mul_le_mul_of_nonneg_left hexp hBpos
        exact mul_le_mul_of_nonneg_right (hcoef.trans hBC) hE
  · intro i hi
    have hdelta : s*(b i-b (i+1)) ≤ T :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hstep hi).1) hs
    have hin := hins i hi
    rw [show 4*Real.pi+η = s-η by dsimp [s]; ring] at hin
    exact normalize_insertion hBpos hCins (mul_nonneg hη.le (hb i hi.le))
      (hG i hi.le) (hG (i+1) (by omega)) (hstep hi).2 hdelta (hU i hi) hin
  · intro i hi
    have hdwindow (l : ℕ) (hlo : i-k ≤ l) (hli : l ≤ i) :
        2*η*(b l-b i) ≤ T ∧ G l/G i ≤ M := by
      obtain ⟨habs, hratio⟩ := hwindow hli hi (by omega)
      refine ⟨?_, hratio⟩
      calc
        _ ≤ 2*η*((k:ℝ)*D) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans habs) (by positivity)
        _ ≤ T := mul_le_mul_of_nonneg_right (by dsimp [s]; linarith [Real.pi_pos]) hkD
    obtain ⟨hP, _, hI⟩ := hnon (i-k) (by omega)
    have hGi := hG (i-k) (by omega)
    have hwinU (l : ℕ) (hl : l ∈ Finset.Ico (i-k) i) : 0 ≤ U l :=
      hU l ((Finset.mem_Ico.mp hl).2.trans_le hi)
    have hsum : 0 ≤ ∑ l ∈ Finset.Ico (i-k) i, U l/G l :=
      Finset.sum_nonneg fun l hl => div_nonneg (hwinU l hl)
        (hG l ((Finset.mem_Ico.mp hl).2.le.trans hi)).le
    exact (normalize_disk hBpos (zero_le_one.trans hM) hT hη.le hE (hb i hi)
      (fun l hl => hG l (hl.trans hi)) hG₀ hdwindow hP hI hwinU (hdisk i hi)).trans
        (mul_le_mul_of_nonneg_right hCins (by positivity))

end SigmaModel.GapNormalizeThree
