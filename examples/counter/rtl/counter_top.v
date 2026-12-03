module counter_top (
    input wire clk,
    input wire rst_n,
    input wire clear,
    input wire enable,
    output wire [3:0] count,
    output wire at_limit
);
    step_counter #(.LIMIT(4'd7)) counter (
        .clk(clk),
        .rst_n(rst_n),
        .clear(clear),
        .enable(enable),
        .count(count)
    );

    assign at_limit = count == 4'd7;
endmodule

module step_counter #(
    parameter [3:0] LIMIT = 4'd7
) (
    input wire clk,
    input wire rst_n,
    input wire clear,
    input wire enable,
    output reg [3:0] count
);
    always @(posedge clk) begin
        if (!rst_n || clear)
            count <= 4'd0;
        else if (enable && count < LIMIT)
            count <= count + 4'd1;
    end
endmodule
