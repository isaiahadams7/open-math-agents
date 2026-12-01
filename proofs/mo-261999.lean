import OMAStatements.S_mo_261999
import Mathlib

open Filter Topology
open scoped InnerProductSpace ENNReal ComplexConjugate
open OMA.S_mo_261999

namespace OMA.P_mo_261999

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The finite rank operator `z ↦ ∑ ⟪y, z⟫ x` attached to a list of pairs `(x, y)`. -/
noncomputable def op (l : List (H × H)) : H →L[ℂ] H :=
  (l.map fun p => InnerProductSpace.rankOne ℂ p.1 p.2).sum

/-- The pairing `∑ ⟪y, K x⟫` (the trace of `K * op l`) attached to a list of pairs `(x, y)`. -/
noncomputable def phi (K : H →L[ℂ] H) (l : List (H × H)) : ℂ :=
  (l.map fun p => ⟪p.2, K p.1⟫_ℂ).sum

/-- Transform a list of pairs by two operators. -/
noncomputable def tw (A B : H →L[ℂ] H) (l : List (H × H)) : List (H × H) :=
  l.map fun p => (A p.1, B p.2)

/-- `op` of a cons. -/
lemma op_cons (p : H × H) (l : List (H × H)) :
    op (p :: l) = InnerProductSpace.rankOne ℂ p.1 p.2 + op l := by simp [op]

/-- `op` of an append. -/
lemma op_append (l l' : List (H × H)) : op (l ++ l') = op l + op l' := by simp [op]

/-- `phi` of a cons. -/
lemma phi_cons (K : H →L[ℂ] H) (p : H × H) (l : List (H × H)) :
    phi K (p :: l) = ⟪p.2, K p.1⟫_ℂ + phi K l := by simp [phi]

/-- `phi` of an append. -/
lemma phi_append (K : H →L[ℂ] H) (l l' : List (H × H)) :
    phi K (l ++ l') = phi K l + phi K l' := by simp [phi]

/-- `tw` of a cons. -/
lemma tw_cons (A B : H →L[ℂ] H) (p : H × H) (l : List (H × H)) :
    tw A B (p :: l) = (A p.1, B p.2) :: tw A B l := by simp [tw]

/-- `op` of a transformed list. -/
lemma op_tw (A B : H →L[ℂ] H) (l : List (H × H)) :
    op (tw A B l) = A * op l * ContinuousLinearMap.adjoint B := by
  induction l with
  | nil => simp [tw, op]
  | cons p l ih =>
    rw [tw_cons, op_cons, ih, op_cons]
    ext z
    simp [ContinuousLinearMap.adjoint_inner_right]

/-- `phi` of a transformed list. -/
lemma phi_tw (K A B : H →L[ℂ] H) (l : List (H × H)) :
    phi K (tw A B l) = phi (ContinuousLinearMap.adjoint B * K * A) l := by
  induction l with
  | nil => simp [tw, phi]
  | cons p l ih =>
    rw [tw_cons, phi_cons, ih, phi_cons]
    simp [ContinuousLinearMap.adjoint_inner_right]

/-- `phi` is additive in the operator. -/
lemma phi_add (K K' : H →L[ℂ] H) (l : List (H × H)) :
    phi (K + K') l = phi K l + phi K' l := by
  induction l with
  | nil => simp [phi]
  | cons p l ih =>
    rw [phi_cons, phi_cons, phi_cons, ih]
    simp [inner_add_right]
    ring

/-- `phi` is homogeneous in the operator. -/
lemma phi_smul (c : ℂ) (K : H →L[ℂ] H) (l : List (H × H)) :
    phi (c • K) l = c * phi K l := by
  induction l with
  | nil => simp [phi]
  | cons p l ih =>
    rw [phi_cons, phi_cons, ih]
    simp [inner_smul_right]
    ring

/-- A crude bound for `phi`. -/
lemma phi_bound (l : List (H × H)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ K : H →L[ℂ] H, ‖phi K l‖ ≤ ‖K‖ * C := by
  induction l with
  | nil => exact ⟨0, le_refl _, fun K => by simp [phi]⟩
  | cons p l ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨‖p.1‖ * ‖p.2‖ + C, by positivity, fun K => ?_⟩
    rw [phi_cons]
    have h1 : ‖⟪p.2, K p.1⟫_ℂ‖ ≤ ‖p.2‖ * (‖K‖ * ‖p.1‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _))
    have := h K
    calc ‖⟪p.2, K p.1⟫_ℂ + phi K l‖ ≤ ‖⟪p.2, K p.1⟫_ℂ‖ + ‖phi K l‖ := norm_add_le _ _
      _ ≤ ‖p.2‖ * (‖K‖ * ‖p.1‖) + ‖K‖ * C := add_le_add h1 this
      _ = ‖K‖ * (‖p.1‖ * ‖p.2‖ + C) := by ring

/-- The trace of `K * op l` computed in a Hilbert basis equals `phi K l`. -/
lemma hasSum_phi (e : HilbertBasis ℕ ℂ H) (K : H →L[ℂ] H) (l : List (H × H)) :
    HasSum (fun n => ⟪e n, K (op l (e n))⟫_ℂ) (phi K l) := by
  induction l with
  | nil => simp [phi, op]
  | cons p l ih =>
    rw [phi_cons]
    have h1 := e.hasSum_inner_mul_inner p.2 (K p.1)
    have h2 : (fun n => ⟪e n, K (op (p :: l) (e n))⟫_ℂ) =
        fun n => ⟪p.2, e n⟫_ℂ * ⟪e n, K p.1⟫_ℂ + ⟪e n, K (op l (e n))⟫_ℂ := by
      funext n
      rw [op_cons]
      simp only [ContinuousLinearMap.add_apply, InnerProductSpace.rankOne_apply, map_add,
        map_smul, inner_add_right, inner_smul_right]
    rw [h2]
    exact h1.add ih

/-- The projection onto the span of the first `N` basis vectors. -/
noncomputable def P (e : HilbertBasis ℕ ℂ H) (N : ℕ) : H →L[ℂ] H :=
  ∑ n ∈ Finset.range N, InnerProductSpace.rankOne ℂ (e n) (e n)

/-- Formula for `P`. -/
lemma P_apply (e : HilbertBasis ℕ ℂ H) (N : ℕ) (z : H) :
    P e N z = ∑ n ∈ Finset.range N, ⟪e n, z⟫_ℂ • e n := by
  simp [P]

/-- `P` is symmetric. -/
lemma P_inner (e : HilbertBasis ℕ ℂ H) (N : ℕ) (u v : H) :
    ⟪P e N u, v⟫_ℂ = ⟪u, P e N v⟫_ℂ := by
  rw [P_apply, P_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

/-- `P` is self-adjoint. -/
lemma P_adj (e : HilbertBasis ℕ ℂ H) (N : ℕ) :
    ContinuousLinearMap.adjoint (P e N) = P e N :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 (P_inner e N)).symm

/-- The projections are nested. -/
lemma P_comp (e : HilbertBasis ℕ ℂ H) {N₀ N : ℕ} (h : N₀ ≤ N) (z : H) :
    P e N₀ (P e N z) = P e N₀ z := by
  rw [P_apply, P_apply e N₀ z]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [P_apply, e.orthonormal.inner_right_sum _
    (Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hm) h))]

/-- The projections are nested, other order. -/
lemma P_comp' (e : HilbertBasis ℕ ℂ H) {N₀ N : ℕ} (h : N₀ ≤ N) (z : H) :
    P e N (P e N₀ z) = P e N₀ z := by
  refine ext_inner_right ℂ fun w => ?_
  rw [P_inner, P_inner, P_comp e h, P_inner]

/-- Operator form of nestedness. -/
lemma P_mul (e : HilbertBasis ℕ ℂ H) {N₀ N : ℕ} (h : N₀ ≤ N) :
    P e N₀ * P e N = P e N₀ := by
  ext z; simpa using P_comp e h z

/-- Operator form of nestedness, other order. -/
lemma P_mul' (e : HilbertBasis ℕ ℂ H) {N₀ N : ℕ} (h : N₀ ≤ N) :
    P e N * P e N₀ = P e N₀ := by
  ext z; simpa using P_comp' e h z

/-- A symmetric idempotent is a contraction. -/
lemma proj_norm_le (E : H →L[ℂ] H) (hs : ∀ u v, ⟪E u, v⟫_ℂ = ⟪u, E v⟫_ℂ)
    (hi : E * E = E) (z : H) : ‖E z‖ ≤ ‖z‖ := by
  have h1 : ‖E z‖ ^ 2 = RCLike.re ⟪z, E z⟫_ℂ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hs]
    have : E (E z) = E z := by
      have := congrArg (fun T : H →L[ℂ] H => T z) hi
      simpa using this
    rw [this]
  have h2 : RCLike.re ⟪z, E z⟫_ℂ ≤ ‖z‖ * ‖E z‖ := re_inner_le_norm _ _
  nlinarith [norm_nonneg (E z), norm_nonneg z]

/-- Partial sums converge strongly. -/
lemma P_tendsto (e : HilbertBasis ℕ ℂ H) (x : H) :
    Tendsto (fun N => P e N x) atTop (𝓝 x) := by
  have h := (e.hasSum_repr x).tendsto_sum_nat
  refine h.congr fun N => ?_
  rw [P_apply]
  simp [HilbertBasis.repr_apply_apply]

/-- Parseval. -/
lemma parseval (e : HilbertBasis ℕ ℂ H) (x : H) :
    HasSum (fun n => ‖⟪e n, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (e.hasSum_inner_mul_inner x x)
  have h1 : (fun n => Complex.reCLM (⟪x, e n⟫_ℂ * ⟪e n, x⟫_ℂ)) = fun n => ‖⟪e n, x⟫_ℂ‖ ^ 2 := by
    funext n
    rw [Complex.reCLM_apply, ← inner_conj_symm x (e n), Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have h2 : Complex.reCLM ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
    rw [Complex.reCLM_apply, ← inner_self_eq_norm_sq (𝕜 := ℂ) x]
    rfl
  rw [h1, h2] at h
  exact h

/-- The Hilbert Schmidt norm of an operator and of its adjoint agree. -/
lemma hs_adj (e : HilbertBasis ℕ ℂ H) (C : H →L[ℂ] H) :
    ∑' n, ENNReal.ofReal (‖C (e n)‖ ^ 2) =
      ∑' n, ENNReal.ofReal (‖ContinuousLinearMap.adjoint C (e n)‖ ^ 2) := by
  have key : ∀ x : H, ENNReal.ofReal (‖x‖ ^ 2) = ∑' m, ENNReal.ofReal (‖⟪e m, x⟫_ℂ‖ ^ 2) := by
    intro x
    rw [← (parseval e x).tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (parseval e x).summable
  simp_rw [key]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun m => tsum_congr fun n => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← norm_inner_symm]

/-- The adjoint of the identity. -/
lemma adj_one : ContinuousLinearMap.adjoint (1 : H →L[ℂ] H) = 1 := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_one]

/-- Scaling the first components scales `op`. -/
lemma op_scale (c : ℂ) (l : List (H × H)) : op (tw (c • (1 : H →L[ℂ] H)) 1 l) = c • op l := by
  rw [op_tw, adj_one]
  ext z
  simp

/-- Scaling the first components scales `phi`. -/
lemma phi_scale (c : ℂ) (K : H →L[ℂ] H) (l : List (H × H)) :
    phi K (tw (c • (1 : H →L[ℂ] H)) 1 l) = c * phi K l := by
  rw [phi_tw, ← phi_smul, adj_one]
  congr 1
  ext z
  simp

/-- `op` of a list indexed by a range. -/
lemma op_map_range (x y : ℕ → H) (M : ℕ) :
    op ((List.range M).map fun n => (x n, y n)) =
      ∑ n ∈ Finset.range M, InnerProductSpace.rankOne ℂ (x n) (y n) := by
  induction M with
  | zero => simp [op]
  | succ M ih =>
    rw [List.range_succ, List.map_append, op_append, ih, Finset.sum_range_succ]
    simp [op]

/-- `phi` of a list indexed by a range. -/
lemma phi_map_range (K : H →L[ℂ] H) (x y : ℕ → H) (M : ℕ) :
    phi K ((List.range M).map fun n => (x n, y n)) =
      ∑ n ∈ Finset.range M, ⟪y n, K (x n)⟫_ℂ := by
  induction M with
  | zero => simp [phi]
  | succ M ih =>
    rw [List.range_succ, List.map_append, phi_append, ih, Finset.sum_range_succ]
    simp [phi]

/-- `K` pairs with finite rank contractions with bound `t`. -/
def Bd (K : H →L[ℂ] H) (t : ℝ) : Prop := ∀ l : List (H × H), ‖op l‖ ≤ 1 → ‖phi K l‖ ≤ t

/-- Additivity of the bound. -/
lemma Bd.add {K K' : H →L[ℂ] H} {t t' : ℝ} (h : Bd K t) (h' : Bd K' t') :
    Bd (K + K') (t + t') := fun l hl => by
  rw [phi_add]
  exact (norm_add_le _ _).trans (add_le_add (h l hl) (h' l hl))

/-- Monotonicity of the bound. -/
lemma Bd.mono {K : H →L[ℂ] H} {t t' : ℝ} (h : Bd K t) (htt : t ≤ t') : Bd K t' :=
  fun l hl => (h l hl).trans htt

/-- The bound is stable under multiplication by contractions. -/
lemma Bd.conj {K : H →L[ℂ] H} {t : ℝ} (h : Bd K t) (A B : H →L[ℂ] H) (hA : ‖A‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) : Bd (B * K * A) t := fun l hl => by
  have h1 : phi (B * K * A) l = phi K (tw A (ContinuousLinearMap.adjoint B) l) := by
    rw [phi_tw, ContinuousLinearMap.adjoint_adjoint]
  rw [h1]
  apply h
  rw [op_tw, ContinuousLinearMap.adjoint_adjoint]
  calc ‖A * op l * B‖ ≤ ‖A * op l‖ * ‖B‖ := norm_mul_le _ _
    _ ≤ (‖A‖ * ‖op l‖) * ‖B‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * 1) * 1 := by gcongr
    _ = 1 := by norm_num

/-- The bound for operators of norm at most `r`. -/
lemma Bd.scale {K : H →L[ℂ] H} {M : ℝ} (h : Bd K M) (l : List (H × H)) (r : ℝ) (hr : 0 < r)
    (hl : ‖op l‖ ≤ r) : ‖phi K l‖ ≤ M * r := by
  have hr' : (0 : ℝ) < r⁻¹ := inv_pos.2 hr
  have hn : ‖((r⁻¹ : ℝ) : ℂ)‖ = r⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg hr'.le]
  have h1 := h (tw (((r⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H)) 1 l) (by
    rw [op_scale, norm_smul, hn]
    calc r⁻¹ * ‖op l‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hl hr'.le
      _ = 1 := inv_mul_cancel₀ hr.ne')
  rw [phi_scale, norm_mul, hn] at h1
  calc ‖phi K l‖ = r * (r⁻¹ * ‖phi K l‖) := by field_simp
    _ ≤ r * M := mul_le_mul_of_nonneg_left h1 hr.le
    _ = M * r := mul_comm _ _

/-- A unit complex number rotating `v` to its norm. -/
lemma exists_phase (v : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ c * v = (‖v‖ : ℂ) := by
  by_cases hv : v = 0
  · exact ⟨1, by simp, by simp [hv]⟩
  · have hv' : (‖v‖ : ℂ) ≠ 0 := by
      simpa using hv
    refine ⟨conj v / (‖v‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
      exact div_self (norm_ne_zero_iff.2 hv)
    · rw [div_mul_eq_mul_div, Complex.conj_mul']
      field_simp

/-- The bump lemma: adding a small perturbation to a near maximizer. -/
lemma bump {K : H →L[ℂ] H} {M η : ℝ} (hK : Bd K M) (l₁ : List (H × H))
    (hl₁ : M - η ≤ (phi K l₁).re) (A B : H →L[ℂ] H) (t r : ℝ) (hr : 0 < r)
    (hn : ∀ G : H →L[ℂ] H, ‖G‖ ≤ 1 → ∀ c : ℂ, ‖c‖ = 1 →
      ‖op l₁ + ((t : ℂ) * c) • (A * G * B)‖ ≤ r)
    (l : List (H × H)) (hl : ‖op l‖ ≤ 1) :
    t * ‖phi (B * K * A) l‖ ≤ M * r - (M - η) := by
  obtain ⟨c, hc, hcv⟩ := exists_phase (phi (B * K * A) l)
  have h2 := hK.scale
    (l₁ ++ tw (((t : ℂ) * c) • (1 : H →L[ℂ] H)) 1 (tw A (ContinuousLinearMap.adjoint B) l)) r hr
    (by
      rw [op_append, op_scale, op_tw, ContinuousLinearMap.adjoint_adjoint]
      exact hn (op l) hl c hc)
  have h3 : phi K
      (l₁ ++ tw (((t : ℂ) * c) • (1 : H →L[ℂ] H)) 1 (tw A (ContinuousLinearMap.adjoint B) l)) =
      phi K l₁ + ((t * ‖phi (B * K * A) l‖ : ℝ) : ℂ) := by
    rw [phi_append, phi_scale, phi_tw, ContinuousLinearMap.adjoint_adjoint, mul_assoc, hcv]
    push_cast
    ring
  rw [h3] at h2
  have h4 := Complex.re_le_norm (phi K l₁ + ((t * ‖phi (B * K * A) l‖ : ℝ) : ℂ))
  rw [Complex.add_re, Complex.ofReal_re] at h4
  linarith

/-- The complementary projection. -/
noncomputable def Q (e : HilbertBasis ℕ ℂ H) (N : ℕ) : H →L[ℂ] H := 1 - P e N

/-- `P` is idempotent. -/
lemma P_idem (e : HilbertBasis ℕ ℂ H) (N : ℕ) : P e N * P e N = P e N := P_mul e le_rfl

/-- `Q` is symmetric. -/
lemma Q_inner (e : HilbertBasis ℕ ℂ H) (N : ℕ) (u v : H) :
    ⟪Q e N u, v⟫_ℂ = ⟪u, Q e N v⟫_ℂ := by
  simp [Q, inner_sub_left, inner_sub_right, P_inner]

/-- `Q` is idempotent. -/
lemma Q_idem (e : HilbertBasis ℕ ℂ H) (N : ℕ) : Q e N * Q e N = Q e N := by
  simp [Q, sub_mul, mul_sub, P_idem]

/-- `P₀ Q = 0`. -/
lemma P_mul_Q (e : HilbertBasis ℕ ℂ H) {N₀ N : ℕ} (h : N₀ ≤ N) : P e N₀ * Q e N = 0 := by
  simp [Q, mul_sub, P_mul e h]

/-- `Q P₀ = 0`. -/
lemma Q_mul_P (e : HilbertBasis ℕ ℂ H) {N₀ N : ℕ} (h : N₀ ≤ N) : Q e N * P e N₀ = 0 := by
  simp [Q, sub_mul, P_mul' e h]

/-- The ranges of `P₀` and `Q` are orthogonal. -/
lemma orth (e : HilbertBasis ℕ ℂ H) {N₀ N : ℕ} (h : N₀ ≤ N) (u v : H) :
    ⟪P e N₀ u, Q e N v⟫_ℂ = 0 := by
  rw [P_inner]
  have := congrArg (fun T : H →L[ℂ] H => T v) (P_mul_Q e h)
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.zero_apply] at this
  rw [this, inner_zero_right]

/-- Pythagoras for orthogonal vectors. -/
lemma orth_sq (u v : H) (h : ⟪u, v⟫_ℂ = 0) : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [@norm_add_sq ℂ, h]
  simp

/-- `P` is a contraction. -/
lemma P_le (e : HilbertBasis ℕ ℂ H) (N : ℕ) (z : H) : ‖P e N z‖ ≤ ‖z‖ :=
  proj_norm_le _ (P_inner e N) (P_idem e N) z

/-- `Q` is a contraction. -/
lemma Q_le (e : HilbertBasis ℕ ℂ H) (N : ℕ) (z : H) : ‖Q e N z‖ ≤ ‖z‖ :=
  proj_norm_le _ (Q_inner e N) (Q_idem e N) z

/-- `P` has norm at most one. -/
lemma P_norm (e : HilbertBasis ℕ ℂ H) (N : ℕ) : ‖P e N‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simpa using P_le e N z

/-- `Q` has norm at most one. -/
lemma Q_norm (e : HilbertBasis ℕ ℂ H) (N : ℕ) : ‖Q e N‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simpa using Q_le e N z

/-- Bessel type inequality for `P₀` and `Q`. -/
lemma pyth (e : HilbertBasis ℕ ℂ H) {N₀ N : ℕ} (h : N₀ ≤ N) (z : H) :
    ‖P e N₀ z‖ ^ 2 + ‖Q e N z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have hi : (P e N₀ + Q e N) * (P e N₀ + Q e N) = P e N₀ + Q e N := by
    simp [add_mul, mul_add, P_idem, Q_idem, P_mul_Q e h, Q_mul_P e h]
  have hs : ∀ u v, ⟪(P e N₀ + Q e N) u, v⟫_ℂ = ⟪u, (P e N₀ + Q e N) v⟫_ℂ := by
    intro u v
    simp [inner_add_left, inner_add_right, P_inner, Q_inner]
  have h1 := proj_norm_le _ hs hi z
  have h2 : ‖(P e N₀ + Q e N) z‖ ^ 2 = ‖P e N₀ z‖ ^ 2 + ‖Q e N z‖ ^ 2 := by
    rw [ContinuousLinearMap.add_apply]
    exact orth_sq _ _ (orth e h z z)
  rw [← h2]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Contractions decrease norms. -/
lemma contr (G : H →L[ℂ] H) (hG : ‖G‖ ≤ 1) (w : H) : ‖G w‖ ≤ ‖w‖ :=
  (G.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) hG)

/-- Comparison of nonnegative reals through squares. -/
lemma le_of_sq (a b : ℝ) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hh
  push_neg at hh
  nlinarith [mul_pos (sub_pos.2 hh) (lt_of_le_of_lt hb hh), mul_nonneg hb (sub_pos.2 hh).le]

/-- Norm estimate, diagonal block. -/
lemma norm_i (e : HilbertBasis ℕ ℂ H) {N₀ N : ℕ} (h : N₀ ≤ N) (G₀ G : H →L[ℂ] H)
    (hG₀ : ‖G₀‖ ≤ 1) (hG : ‖G‖ ≤ 1) (c : ℂ) (hc : ‖c‖ = 1) :
    ‖P e N₀ * G₀ * P e N₀ + (((1 : ℝ) : ℂ) * c) • (Q e N * G * Q e N)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  show ‖P e N₀ (G₀ (P e N₀ z)) + (((1 : ℝ) : ℂ) * c) • Q e N (G (Q e N z))‖ ≤ 1 * ‖z‖
  rw [one_mul]
  have ho : ⟪P e N₀ (G₀ (P e N₀ z)), (((1 : ℝ) : ℂ) * c) • Q e N (G (Q e N z))⟫_ℂ = 0 := by
    rw [inner_smul_right, orth e h, mul_zero]
  have h1 : ‖P e N₀ (G₀ (P e N₀ z))‖ ≤ ‖P e N₀ z‖ := (P_le e N₀ _).trans (contr G₀ hG₀ _)
  have h2 : ‖(((1 : ℝ) : ℂ) * c) • Q e N (G (Q e N z))‖ ≤ ‖Q e N z‖ := by
    rw [norm_smul, norm_mul, hc]
    simp only [Complex.ofReal_one, norm_one, one_mul]
    exact (Q_le e N _).trans (contr G hG _)
  have h3 := pyth e h z
  apply le_of_sq _ _ (norm_nonneg z)
  rw [orth_sq _ _ ho]
  nlinarith [norm_nonneg (P e N₀ (G₀ (P e N₀ z))),
    norm_nonneg ((((1 : ℝ) : ℂ) * c) • Q e N (G (Q e N z))), norm_nonneg (P e N₀ z),
    norm_nonneg (Q e N z), pow_le_pow_left₀ (norm_nonneg _) h1 2,
    pow_le_pow_left₀ (norm_nonneg _) h2 2]

/-- Norm estimate, first off diagonal block. -/
lemma norm_ii (e : HilbertBasis ℕ ℂ H) {N₀ N : ℕ} (h : N₀ ≤ N) (G₀ G : H →L[ℂ] H)
    (hG₀ : ‖G₀‖ ≤ 1) (hG : ‖G‖ ≤ 1) (c : ℂ) (hc : ‖c‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    ‖P e N₀ * G₀ * P e N₀ + ((t : ℂ) * c) • (P e N₀ * G * Q e N)‖ ≤ 1 + t ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  show ‖P e N₀ (G₀ (P e N₀ z)) + ((t : ℂ) * c) • P e N₀ (G (Q e N z))‖ ≤ (1 + t ^ 2) * ‖z‖
  have h1 : ‖P e N₀ (G₀ (P e N₀ z))‖ ≤ ‖P e N₀ z‖ := (P_le e N₀ _).trans (contr G₀ hG₀ _)
  have h2 : ‖((t : ℂ) * c) • P e N₀ (G (Q e N z))‖ ≤ t * ‖Q e N z‖ := by
    rw [norm_smul, norm_mul, hc, Complex.norm_real, Real.norm_of_nonneg ht, mul_one]
    exact mul_le_mul_of_nonneg_left ((P_le e N₀ _).trans (contr G hG _)) ht
  have h3 := pyth e h z
  have h4 : ‖P e N₀ (G₀ (P e N₀ z)) + ((t : ℂ) * c) • P e N₀ (G (Q e N z))‖ ≤
      ‖P e N₀ z‖ + t * ‖Q e N z‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
  refine h4.trans ?_
  apply le_of_sq _ _ (by positivity)
  have ha := norm_nonneg (P e N₀ z)
  have hb := norm_nonneg (Q e N z)
  have hz := norm_nonneg z
  have h5 : (‖P e N₀ z‖ + t * ‖Q e N z‖) ^ 2 ≤ (1 + t ^ 2) * ‖z‖ ^ 2 := by
    nlinarith [sq_nonneg (t * ‖P e N₀ z‖ - ‖Q e N z‖), sq_nonneg t]
  have h6 : (1 + t ^ 2) * ‖z‖ ^ 2 ≤ ((1 + t ^ 2) * ‖z‖) ^ 2 := by
    have : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
    nlinarith [sq_nonneg ‖z‖, sq_nonneg t, mul_nonneg (sq_nonneg t) (sq_nonneg ‖z‖),
      mul_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg t)) (sq_nonneg ‖z‖)]
  exact h5.trans h6

/-- Norm estimate, second off diagonal block. -/
lemma norm_iii (e : HilbertBasis ℕ ℂ H) {N₀ N : ℕ} (h : N₀ ≤ N) (G₀ G : H →L[ℂ] H)
    (hG₀ : ‖G₀‖ ≤ 1) (hG : ‖G‖ ≤ 1) (c : ℂ) (hc : ‖c‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    ‖P e N₀ * G₀ * P e N₀ + ((t : ℂ) * c) • (Q e N * G * P e N₀)‖ ≤ 1 + t ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  show ‖P e N₀ (G₀ (P e N₀ z)) + ((t : ℂ) * c) • Q e N (G (P e N₀ z))‖ ≤ (1 + t ^ 2) * ‖z‖
  have ho : ⟪P e N₀ (G₀ (P e N₀ z)), ((t : ℂ) * c) • Q e N (G (P e N₀ z))⟫_ℂ = 0 := by
    rw [inner_smul_right, orth e h, mul_zero]
  have h1 : ‖P e N₀ (G₀ (P e N₀ z))‖ ≤ ‖z‖ :=
    ((P_le e N₀ _).trans (contr G₀ hG₀ _)).trans (P_le e N₀ z)
  have h2 : ‖((t : ℂ) * c) • Q e N (G (P e N₀ z))‖ ≤ t * ‖z‖ := by
    rw [norm_smul, norm_mul, hc, Complex.norm_real, Real.norm_of_nonneg ht, mul_one]
    exact mul_le_mul_of_nonneg_left
      (((Q_le e N _).trans (contr G hG _)).trans (P_le e N₀ z)) ht
  apply le_of_sq _ _ (by positivity)
  rw [orth_sq _ _ ho]
  have hz := norm_nonneg z
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h7 : (1 + t ^ 2) * ‖z‖ ^ 2 ≤ ((1 + t ^ 2) * ‖z‖) ^ 2 := by
    nlinarith [sq_nonneg ‖z‖, sq_nonneg t, mul_nonneg (sq_nonneg t) (sq_nonneg ‖z‖),
      mul_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg t)) (sq_nonneg ‖z‖)]
  nlinarith

/-- Compressions of a list converge in `phi`. -/
lemma phi_P_tendsto (e : HilbertBasis ℕ ℂ H) (K : H →L[ℂ] H) (l : List (H × H)) :
    Tendsto (fun N => phi K (tw (P e N) (P e N) l)) atTop (𝓝 (phi K l)) := by
  induction l with
  | nil => simp [tw, phi]
  | cons p l ih =>
    have h1 : Tendsto (fun N => ⟪P e N p.2, K (P e N p.1)⟫_ℂ) atTop (𝓝 ⟪p.2, K p.1⟫_ℂ) :=
      (P_tendsto e p.2).inner ((K.continuous.tendsto _).comp (P_tendsto e p.1))
    have h2 := h1.add ih
    rw [phi_cons]
    refine h2.congr fun N => ?_
    rw [tw_cons, phi_cons]

/-- The shrinking property: the compressions `P_N K P_N` approximate `K` in the dual norm. -/
lemma shrink (e : HilbertBasis ℕ ℂ H) (K : H →L[ℂ] H) (M₀ : ℝ) (hK : Bd K M₀) (ε : ℝ)
    (hε : 0 < ε) : ∃ N₀, ∀ N, N₀ ≤ N → Bd (K - P e N * K * P e N) ε := by
  have hne : {r : ℝ | ∃ l : List (H × H), ‖op l‖ ≤ 1 ∧ r = ‖phi K l‖}.Nonempty :=
    ⟨_, [], by simp [op], rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ l : List (H × H), ‖op l‖ ≤ 1 ∧ r = ‖phi K l‖} :=
    ⟨M₀, fun r hr => by obtain ⟨l, hl, rfl⟩ := hr; exact hK l hl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ,
      M = sSup {r : ℝ | ∃ l : List (H × H), ‖op l‖ ≤ 1 ∧ r = ‖phi K l‖} := ⟨_, rfl⟩
  have hM : Bd K M := fun l hl => by
    rw [hMdef]
    exact le_csSup hbdd ⟨l, hl, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM [] (by simp [op]))
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * (2 * M + 5) ≤ ε := by
    refine ⟨min 1 (ε / (2 * M + 5)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have h5 : (0 : ℝ) < 2 * M + 5 := by positivity
    calc min 1 (ε / (2 * M + 5)) * (2 * M + 5) ≤ ε / (2 * M + 5) * (2 * M + 5) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) h5.le
      _ = ε := by field_simp
  have hη : 0 < δ ^ 2 := by positivity
  obtain ⟨r, ⟨l₀, hl₀, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne
    (show M - δ ^ 2 < sSup {r : ℝ | ∃ l : List (H × H), ‖op l‖ ≤ 1 ∧ r = ‖phi K l‖} by
      rw [← hMdef]; linarith)
  obtain ⟨c, hc, hcv⟩ := exists_phase (phi K l₀)
  have hG₀ : ‖op (tw (c • (1 : H →L[ℂ] H)) 1 l₀)‖ ≤ 1 := by
    rw [op_scale, norm_smul, hc, one_mul]
    exact hl₀
  have hphi₀ : phi K (tw (c • (1 : H →L[ℂ] H)) 1 l₀) = (‖phi K l₀‖ : ℂ) := by
    rw [phi_scale, hcv]
  have hev : ∀ᶠ N in atTop, M - δ ^ 2 <
      (phi K (tw (P e N) (P e N) (tw (c • (1 : H →L[ℂ] H)) 1 l₀))).re := by
    have ht := (Complex.continuous_re.tendsto _).comp
      (phi_P_tendsto e K (tw (c • (1 : H →L[ℂ] H)) 1 l₀))
    refine ht.eventually (lt_mem_nhds ?_)
    rw [hphi₀, Complex.ofReal_re]
    exact hr
  obtain ⟨N₀, hN₀⟩ := hev.exists
  have hop₁ : op (tw (P e N₀) (P e N₀) (tw (c • (1 : H →L[ℂ] H)) 1 l₀)) =
      P e N₀ * op (tw (c • (1 : H →L[ℂ] H)) 1 l₀) * P e N₀ := by
    rw [op_tw, P_adj]
  have hi : ∀ N, N₀ ≤ N → Bd (Q e N * K * Q e N) (δ ^ 2) := by
    intro N hN l hl
    have := bump hM _ hN₀.le (Q e N) (Q e N) 1 1 one_pos
      (fun G hG c' hc' => by rw [hop₁]; exact norm_i e hN _ G hG₀ hG c' hc') l hl
    linarith
  have hii : ∀ N, N₀ ≤ N → Bd (Q e N * K * P e N₀) (M * δ + δ) := by
    intro N hN l hl
    have := bump hM _ hN₀.le (P e N₀) (Q e N) δ (1 + δ ^ 2) (by positivity)
      (fun G hG c' hc' => by rw [hop₁]; exact norm_ii e hN _ G hG₀ hG c' hc' δ hδ.le) l hl
    have h2 : δ * ‖phi (Q e N * K * P e N₀) l‖ ≤ δ * (M * δ + δ) := by nlinarith
    exact le_of_mul_le_mul_left h2 hδ
  have hiii : ∀ N, N₀ ≤ N → Bd (P e N₀ * K * Q e N) (M * δ + δ) := by
    intro N hN l hl
    have := bump hM _ hN₀.le (Q e N) (P e N₀) δ (1 + δ ^ 2) (by positivity)
      (fun G hG c' hc' => by rw [hop₁]; exact norm_iii e hN _ G hG₀ hG c' hc' δ hδ.le) l hl
    have h2 : δ * ‖phi (P e N₀ * K * Q e N) l‖ ≤ δ * (M * δ + δ) := by nlinarith
    exact le_of_mul_le_mul_left h2 hδ
  refine ⟨N₀, fun N hN => ?_⟩
  have hQ₀ := hi N₀ le_rfl
  have e1 : Q e N * Q e N₀ = Q e N := by
    simp [Q, sub_mul, mul_sub, P_mul' e hN]
  have e2 : Q e N₀ * P e N = P e N - P e N₀ := by
    simp [Q, sub_mul, P_mul e hN]
  have e3 : P e N * Q e N₀ = P e N - P e N₀ := by
    simp [Q, mul_sub, P_mul' e hN]
  have e4 : Q e N₀ * Q e N = Q e N := by
    simp [Q, sub_mul, mul_sub, P_mul e hN]
  have e5 : Q e N * (Q e N₀ * K * Q e N₀) * P e N = Q e N * K * (P e N - P e N₀) := by
    rw [← e1, ← e2]
    simp only [mul_assoc]
    rw [← mul_assoc (Q e N₀) (Q e N₀), Q_idem]
  have e6 : P e N * (Q e N₀ * K * Q e N₀) * Q e N = (P e N - P e N₀) * K * Q e N := by
    rw [← e3, ← e4]
    simp only [mul_assoc]
    rw [← mul_assoc (Q e N₀) (Q e N₀) (Q e N), Q_idem]
  have hdecomp : K - P e N * K * P e N =
      Q e N * K * Q e N + (Q e N * K * P e N₀ + Q e N * (Q e N₀ * K * Q e N₀) * P e N) +
        (P e N₀ * K * Q e N + P e N * (Q e N₀ * K * Q e N₀) * Q e N) := by
    rw [e5, e6]
    simp only [Q]
    noncomm_ring
  rw [hdecomp]
  refine (((hi N hN).add ((hii N hN).add (hQ₀.conj (P e N) (Q e N) (P_norm e N) (Q_norm e N)))).add
    ((hiii N hN).add (hQ₀.conj (Q e N) (P e N) (Q_norm e N) (P_norm e N)))).mono ?_
  nlinarith

/-- Existence of the resolvent of a nonnegative operator at a negative point. -/
lemma exists_R (A : H →L[ℂ] H) (hA : 0 ≤ A) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : H →L[ℂ] H, (∀ x, A (R x) + (ε : ℂ) • R x = x) ∧ (∀ x, R (A x + (ε : ℂ) • x) = x) := by
  have hs : (-ε) ∉ spectrum ℝ A := fun h => by
    have := spectrum_nonneg_of_nonneg hA h
    linarith
  obtain ⟨u, hu⟩ := spectrum.notMem_iff.1 hs
  refine ⟨-(↑u⁻¹ : H →L[ℂ] H), fun x => ?_, fun x => ?_⟩
  · have h1 : (u : H →L[ℂ] H) * (↑u⁻¹ : H →L[ℂ] H) = 1 := u.mul_inv
    have h2 := congrArg (fun T : H →L[ℂ] H => T x) h1
    rw [hu] at h2
    simp [Algebra.algebraMap_eq_smul_one] at h2
    simp
    convert h2 using 1
    abel
  · have h1 : (↑u⁻¹ : H →L[ℂ] H) * (u : H →L[ℂ] H) = 1 := u.inv_mul
    have h2 := congrArg (fun T : H →L[ℂ] H => T x) h1
    rw [hu] at h2
    simp [Algebra.algebraMap_eq_smul_one] at h2
    simp
    convert h2 using 1
    abel

/-- The approximate polar part `T R` is a contraction, and so is `A R`. -/
lemma W_contr (T A R : H →L[ℂ] H) (ε : ℝ) (hε : 0 < ε) (hpos : A.IsPositive)
    (hTA : ∀ u v, ⟪T u, T v⟫_ℂ = ⟪A u, A v⟫_ℂ) (hR : ∀ x, A (R x) + (ε : ℂ) • R x = x) (x : H) :
    ‖T (R x)‖ ≤ ‖x‖ ∧ ‖A (R x)‖ ≤ ‖x‖ := by
  have h1 : ‖T (R x)‖ ^ 2 = ‖A (R x)‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hTA]
  have h2 : 0 ≤ RCLike.re ⟪A (R x), (ε : ℂ) • R x⟫_ℂ := by
    rw [inner_smul_right]
    have h3 := hpos.re_inner_nonneg_left (R x)
    simp only [RCLike.re_to_complex] at h3 ⊢
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg hε.le h3
  have h4 : ‖A (R x)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h5 := @norm_add_sq ℂ H _ _ _ (A (R x)) ((ε : ℂ) • R x)
    rw [hR x] at h5
    nlinarith [sq_nonneg ‖(ε : ℂ) • R x‖]
  have h6 : ‖A (R x)‖ ≤ ‖x‖ := le_of_sq _ _ (norm_nonneg _) h4
  refine ⟨le_of_sq _ _ (norm_nonneg _) (h1 ▸ h4), h6⟩

/-- Basic facts on the absolute value of an operator. -/
lemma abs_facts (T : H →L[ℂ] H) :
    (CFC.abs T).IsPositive ∧ ∀ u v, ⟪T u, T v⟫_ℂ = ⟪CFC.abs T u, CFC.abs T v⟫_ℂ := by
  have hpos : (CFC.abs T).IsPositive :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).1 (CFC.abs_nonneg T)
  refine ⟨hpos, fun u v => ?_⟩
  have h2 : CFC.abs T * CFC.abs T = star T * T := CFC.abs_mul_abs T
  have h3 := congrArg (fun S : H →L[ℂ] H => S v) h2
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint] at h3
  rw [hpos.inner_left_eq_inner_right, h3, ContinuousLinearMap.adjoint_inner_right]

/-- The trace norm is bounded by the dual norm. -/
lemma traceNorm_le_of_Bd (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H) (t : ℝ) (hT : Bd T t) :
    traceNorm e T ≤ ENNReal.ofReal t := by
  obtain ⟨hpos, hTA⟩ := abs_facts T
  unfold traceNorm
  apply ENNReal.tsum_le_of_sum_range_le
  intro M
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hpos.re_inner_nonneg_right _)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_forall_pos_le_add
  intro ε' hε'
  obtain ⟨R, hR, -⟩ := exists_R (CFC.abs T) (CFC.abs_nonneg T) (ε' / (M + 1)) (by positivity)
  have hW : ∀ x, ‖(T * R) x‖ ≤ ‖x‖ := fun x =>
    (W_contr T (CFC.abs T) R _ (by positivity) hpos hTA hR x).1
  have hWn : ‖T * R‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simpa using hW z
  have hop : op ((List.range M).map fun n => (e n, (T * R) (e n))) =
      P e M * ContinuousLinearMap.adjoint (T * R) := by
    rw [op_map_range]
    ext z
    simp [P, ContinuousLinearMap.adjoint_inner_right]
  have hopn : ‖op ((List.range M).map fun n => (e n, (T * R) (e n)))‖ ≤ 1 := by
    rw [hop]
    calc ‖P e M * ContinuousLinearMap.adjoint (T * R)‖
        ≤ ‖P e M‖ * ‖ContinuousLinearMap.adjoint (T * R)‖ := norm_mul_le _ _
      _ = ‖P e M‖ * ‖T * R‖ := by
        rw [LinearIsometryEquiv.norm_map]
      _ ≤ 1 * 1 := by
        gcongr
        exact P_norm e M
      _ = 1 := by norm_num
  have hb := hT _ hopn
  rw [phi_map_range] at hb
  have hterm : ∀ n, RCLike.re ⟪e n, CFC.abs T (e n)⟫_ℂ ≤
      (⟪(T * R) (e n), T (e n)⟫_ℂ).re + ε' / (M + 1) := by
    intro n
    have hy : CFC.abs T (R (e n)) = e n - ((ε' / (M + 1) : ℝ) : ℂ) • R (e n) :=
      eq_sub_of_add_eq (hR (e n))
    have h1 : ⟪(T * R) (e n), T (e n)⟫_ℂ = ⟪e n, CFC.abs T (e n)⟫_ℂ -
        ((ε' / (M + 1) : ℝ) : ℂ) * ⟪CFC.abs T (R (e n)), e n⟫_ℂ := by
      rw [ContinuousLinearMap.mul_apply, hTA]
      conv_lhs => rw [hy]
      rw [inner_sub_left, inner_smul_left, hpos.inner_left_eq_inner_right (R (e n)) (e n)]
      simp
    have h2 : (⟪CFC.abs T (R (e n)), e n⟫_ℂ).re ≤ 1 := by
      have h3 := (W_contr T (CFC.abs T) R _ (by positivity) hpos hTA hR (e n)).2
      have h4 := norm_inner_le_norm (𝕜 := ℂ) (CFC.abs T (R (e n))) (e n)
      have h5 : ‖e n‖ = 1 := e.orthonormal.1 n
      have h6 := Complex.re_le_norm ⟪CFC.abs T (R (e n)), e n⟫_ℂ
      rw [h5] at h3 h4
      nlinarith
    have h7 : RCLike.re ⟪e n, CFC.abs T (e n)⟫_ℂ = (⟪(T * R) (e n), T (e n)⟫_ℂ).re +
        ε' / (M + 1) * (⟪CFC.abs T (R (e n)), e n⟫_ℂ).re := by
      rw [h1, RCLike.re_to_complex, Complex.sub_re, Complex.re_ofReal_mul]
      ring
    rw [h7]
    have hpos' : (0 : ℝ) ≤ ε' / (M + 1) := by positivity
    nlinarith
  calc ∑ n ∈ Finset.range M, RCLike.re ⟪e n, CFC.abs T (e n)⟫_ℂ
      ≤ ∑ n ∈ Finset.range M, ((⟪(T * R) (e n), T (e n)⟫_ℂ).re + ε' / (M + 1)) :=
        Finset.sum_le_sum fun n _ => hterm n
    _ = (∑ n ∈ Finset.range M, ⟪(T * R) (e n), T (e n)⟫_ℂ).re + M * (ε' / (M + 1)) := by
        rw [Finset.sum_add_distrib, Complex.re_sum]
        simp
    _ ≤ t + ε' := by
        have h8 := Complex.re_le_norm (∑ n ∈ Finset.range M, ⟪(T * R) (e n), T (e n)⟫_ℂ)
        have h9 : (M : ℝ) * (ε' / (M + 1)) ≤ ε' := by
          have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
          rw [← mul_div_assoc, div_le_iff₀ hM1]
          nlinarith [Nat.cast_nonneg (α := ℝ) M]
        linarith

/-- For a positive operator of finite trace the dual norm is bounded by the trace. -/
lemma pos_Bd (e : HilbertBasis ℕ ℂ H) (A B : H →L[ℂ] H) (hB : B.IsPositive) (hBA : B * B = A)
    (τ : ℝ≥0∞) (hτ : τ = ∑' n, ENNReal.ofReal (‖B (e n)‖ ^ 2)) (hfin : τ ≠ ∞) :
    Bd A τ.toReal := by
  intro l hl
  have hs := hasSum_phi e A l
  have hAB : ∀ u v, ⟪u, A v⟫_ℂ = ⟪B u, B v⟫_ℂ := by
    intro u v
    rw [← hBA, ContinuousLinearMap.mul_apply, hB.inner_left_eq_inner_right]
  have hterm : ∀ n, 2 * ‖⟪e n, A (op l (e n))⟫_ℂ‖ ≤ ‖B (e n)‖ ^ 2 + ‖B (op l (e n))‖ ^ 2 := by
    intro n
    rw [hAB]
    have := norm_inner_le_norm (𝕜 := ℂ) (B (e n)) (B (op l (e n)))
    nlinarith [sq_nonneg (‖B (e n)‖ - ‖B (op l (e n))‖)]
  have hBG : ∑' n, ENNReal.ofReal (‖B (op l (e n))‖ ^ 2) ≤ τ := by
    have h1 := hs_adj e (B ∘L op l)
    have h2 : ∀ n, ContinuousLinearMap.adjoint (B ∘L op l) (e n) =
        ContinuousLinearMap.adjoint (op l) (B (e n)) := by
      intro n
      rw [ContinuousLinearMap.adjoint_comp, hB.isSelfAdjoint.adjoint_eq]
      rfl
    simp only [h2, ContinuousLinearMap.comp_apply] at h1
    rw [h1, hτ]
    refine ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
    refine pow_le_pow_left₀ (norm_nonneg _) (contr _ ?_ _) 2
    rw [LinearIsometryEquiv.norm_map]
    exact hl
  have hbound : ∀ s : Finset ℕ, ‖∑ n ∈ s, ⟪e n, A (op l (e n))⟫_ℂ‖ ≤ τ.toReal := by
    intro s
    have h1 : 2 * ‖∑ n ∈ s, ⟪e n, A (op l (e n))⟫_ℂ‖ ≤
        ∑ n ∈ s, (‖B (e n)‖ ^ 2 + ‖B (op l (e n))‖ ^ 2) := by
      calc 2 * ‖∑ n ∈ s, ⟪e n, A (op l (e n))⟫_ℂ‖
          ≤ 2 * ∑ n ∈ s, ‖⟪e n, A (op l (e n))⟫_ℂ‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) zero_le_two
        _ = ∑ n ∈ s, 2 * ‖⟪e n, A (op l (e n))⟫_ℂ‖ := Finset.mul_sum _ _ _
        _ ≤ _ := Finset.sum_le_sum fun n _ => hterm n
    have h2 : ENNReal.ofReal (∑ n ∈ s, (‖B (e n)‖ ^ 2 + ‖B (op l (e n))‖ ^ 2)) ≤ τ + τ := by
      rw [Finset.sum_add_distrib, ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => by positivity)
        (Finset.sum_nonneg fun _ _ => by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      refine add_le_add ?_ ((ENNReal.sum_le_tsum s).trans hBG)
      rw [hτ]
      exact ENNReal.sum_le_tsum s
    have h3 : ∑ n ∈ s, (‖B (e n)‖ ^ 2 + ‖B (op l (e n))‖ ^ 2) ≤ (τ + τ).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨hfin, hfin⟩)).1 h2
    rw [ENNReal.toReal_add hfin hfin] at h3
    linarith
  exact le_of_tendsto' ((continuous_norm.tendsto _).comp hs) hbound

/-- A trace class operator has finite dual norm. -/
lemma Bd_of_traceNorm (e : HilbertBasis ℕ ℂ H) (K : H →L[ℂ] H) (hK : traceNorm e K < ∞) :
    Bd K (traceNorm e K).toReal := by
  obtain ⟨hpos, hTA⟩ := abs_facts K
  have hBpos : (CFC.sqrt (CFC.abs K)).IsPositive :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).1 (CFC.sqrt_nonneg _)
  have hBB : CFC.sqrt (CFC.abs K) * CFC.sqrt (CFC.abs K) = CFC.abs K :=
    CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg K)
  have hτ : traceNorm e K = ∑' n, ENNReal.ofReal (‖CFC.sqrt (CFC.abs K) (e n)‖ ^ 2) := by
    unfold traceNorm
    refine tsum_congr fun n => ?_
    have h := congrArg (fun S : H →L[ℂ] H => S (e n)) hBB
    simp only [ContinuousLinearMap.mul_apply] at h
    rw [← h, ← hBpos.inner_left_eq_inner_right, inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hA := pos_Bd e (CFC.abs K) _ hBpos hBB _ hτ hK.ne
  intro l hl
  apply le_of_forall_pos_le_add
  intro ε' hε'
  obtain ⟨C, hC, hCb⟩ := phi_bound l
  obtain ⟨R, hR, hR'⟩ := exists_R (CFC.abs K) (CFC.abs_nonneg K) (ε' / (C + 1)) (by positivity)
  have hW : ∀ x, ‖(K * R) x‖ ≤ ‖x‖ := fun x =>
    (W_contr K (CFC.abs K) R _ (by positivity) hpos hTA hR x).1
  have hWn : ‖K * R‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simpa using hW z
  have hdec : K = K * R * CFC.abs K + ((ε' / (C + 1) : ℝ) : ℂ) • (K * R) := by
    ext x
    have := congrArg K (hR' x)
    simp only [map_add, map_smul] at this
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.smul_apply]
    exact this.symm
  have h1 : phi (K * R * CFC.abs K) l =
      phi (CFC.abs K) (tw 1 (ContinuousLinearMap.adjoint (K * R)) l) := by
    rw [phi_tw, ContinuousLinearMap.adjoint_adjoint, mul_one]
  have h2 : ‖phi (K * R * CFC.abs K) l‖ ≤ (traceNorm e K).toReal := by
    rw [h1]
    apply hA
    rw [op_tw, ContinuousLinearMap.adjoint_adjoint, one_mul]
    calc ‖op l * (K * R)‖ ≤ ‖op l‖ * ‖K * R‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := by norm_num
  have h3 : ‖phi (K * R) l‖ ≤ C := (hCb _).trans (mul_le_of_le_one_left hC hWn)
  have h4 : phi K l = phi (K * R * CFC.abs K) l + ((ε' / (C + 1) : ℝ) : ℂ) * phi (K * R) l := by
    conv_lhs => rw [hdec]
    rw [phi_add, phi_smul]
  rw [h4]
  have h5 : ‖((ε' / (C + 1) : ℝ) : ℂ) * phi (K * R) l‖ ≤ ε' := by
    have hC1 : (0 : ℝ) < C + 1 := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ε' / (C + 1) * ‖phi (K * R) l‖ ≤ ε' / (C + 1) * C :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ ε' := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hC1]
          nlinarith
  exact (norm_add_le _ _).trans (add_le_add h2 h5)

/-- The square partial sum is the compression by the projection. -/
lemma sps_eq (e : HilbertBasis ℕ ℂ H) (K : H →L[ℂ] H) (N : ℕ) :
    squarePartialSum e K N = P e N * K * P e N := by
  ext z
  unfold squarePartialSum
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, P_apply, P_apply e N z]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    InnerProductSpace.rankOne_apply, map_sum, map_smul, inner_sum, inner_smul_right,
    Finset.sum_smul, smul_smul]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm]

end OMA.P_mo_261999

theorem OMA.solution : type_of% @OMA.S_mo_261999.main := by
  intro H _ _ _ e K hK
  have hB := OMA.P_mo_261999.Bd_of_traceNorm e K hK
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases htop : ε = ∞
  · exact Filter.Eventually.of_forall fun N => by rw [htop]; exact le_top
  · obtain ⟨N₀, hN₀⟩ := OMA.P_mo_261999.shrink e K _ hB ε.toReal (ENNReal.toReal_pos hε.ne' htop)
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    rw [OMA.P_mo_261999.sps_eq]
    refine (OMA.P_mo_261999.traceNorm_le_of_Bd e _ _ (hN₀ N hN)).trans ?_
    rw [ENNReal.ofReal_toReal htop]
